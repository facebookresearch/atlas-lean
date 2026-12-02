/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RookGraph
public import MathlibExt.GameTheory.SnortAlmostOppositionStrategy
public import MathlibExt.GameTheory.SnortOppositionStrategy
import Mathlib.Data.Fin.Rev

/-!
# The Snort outcome on a rook graph

On an `n × m` rook graph with both side lengths positive, reversing both coordinates
is an opposition if both lengths are even. Otherwise the rows or columns fixed by a
coordinate reversal lie in the closed neighborhood of a single opening cell. The
same double reversal is an opposition on the complement of those rows and columns.
In the mixed-parity case we reverse both coordinates: reversing only one, as in the
printed proof, would leave each cell in the same row or column as its image.

## References

* Rylo Ashmore, Beth Ann Austin, Alfie M. Davies, Danny Dyer, and William Kellough,
  *On Graph Automorphisms Related to SNORT*, INTEGERS 26 (2026), Article G2, pp. 1–28,
  Theorem 11 (p. 23) and Lemmas 1 and 3.
* Keiko Kakihara, *Snort: a combinatorial game*, Master's thesis, California State University,
  San Bernardino, 2010, Proposition 3.6 (p. 24), cited by Ashmore et al. for Lemma 1.
-/

namespace MetaMathlibExt

open SimpleGraph

private def rookGraphReversal (n m : ℕ) : rookGraph n m ≃g rookGraph n m :=
  ⟨Fin.revPerm.prodCongr Fin.revPerm, by
    intro u v
    change (rookGraph n m).Adj (u.1.rev, u.2.rev) (v.1.rev, v.2.rev) ↔ _
    simp only [rookGraph_adj, ne_eq, Prod.ext_iff, Fin.rev_inj]⟩

private theorem rookGraphReversal_involutive (n m : ℕ) :
    Function.Involutive (rookGraphReversal n m) := fun v =>
  Prod.ext (Fin.rev_rev v.1) (Fin.rev_rev v.2)

private theorem rev_eq_self_iff {n : ℕ} (i : Fin n) : i.rev = i ↔ 2 * (i : ℕ) + 1 = n := by
  rw [Fin.ext_iff, Fin.val_rev]
  have := i.isLt
  omega

private theorem compl_adj_rookGraphReversal {n m : ℕ} (v : Fin n × Fin m)
    (hn : v.1.rev ≠ v.1) (hm : v.2.rev ≠ v.2) :
    (rookGraph n m)ᶜ.Adj v (rookGraphReversal n m v) := by
  rw [compl_adj, rookGraph_adj]
  exact ⟨fun h => hn ((congrArg Prod.fst h).symm),
    fun h => h.2.elim (fun he => hn he.symm) (fun he => hm he.symm)⟩

private theorem isOpposable_rookGraph_of_even {n m : ℕ} (hn : Even n) (hm : Even m) :
    IsOpposable (rookGraph n m) := by
  refine ⟨rookGraphReversal n m, fun v => ⟨rookGraphReversal_involutive n m v, ?_⟩⟩
  have h₁ : v.1.rev ≠ v.1 := by
    rw [ne_eq, rev_eq_self_iff]
    obtain ⟨k, hk⟩ := hn
    omega
  have h₂ : v.2.rev ≠ v.2 := by
    rw [ne_eq, rev_eq_self_iff]
    obtain ⟨k, hk⟩ := hm
    omega
  have h := (compl_adj _ _ _).mp (compl_adj_rookGraphReversal v h₁ h₂)
  exact ⟨h.1.symm, h.2⟩

private theorem isAlmostOpposable_rookGraph_of_odd {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (h : Odd n ∨ Odd m) : IsAlmostOpposable (rookGraph n m) := by
  let u : Fin n × Fin m := (⟨n / 2, by omega⟩, ⟨m / 2, by omega⟩)
  let S : Set (Fin n × Fin m) := {v | v.1.rev = v.1 ∨ v.2.rev = v.2}
  have hu : u ∈ S := by
    change u.1.rev = u.1 ∨ u.2.rev = u.2
    rw [rev_eq_self_iff, rev_eq_self_iff]
    change 2 * (n / 2) + 1 = n ∨ 2 * (m / 2) + 1 = m
    rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; omega
    · right; omega
  refine ⟨u, S, hu, ?_, ?_⟩
  · intro v hv
    by_cases huv : u = v
    · exact Set.mem_insert_iff.mpr (Or.inl huv.symm)
    refine Set.mem_insert_iff.mpr (Or.inr (rookGraph_adj.mpr ⟨huv, ?_⟩))
    change v.1.rev = v.1 ∨ v.2.rev = v.2 at hv
    rw [rev_eq_self_iff, rev_eq_self_iff] at hv
    rcases hv with hv | hv
    · left
      apply Fin.ext
      change n / 2 = (v.1 : ℕ)
      omega
    · right
      apply Fin.ext
      change m / 2 = (v.2 : ℕ)
      omega
  · obtain ⟨f, hf, _⟩ := (exists_compatible_opposition_iff (S := S)
      (rookGraphReversal_involutive n m)).mpr (fun v hv => by
        change ¬ (v.1.rev = v.1 ∨ v.2.rev = v.2) at hv
        refine ⟨?_, compl_adj_rookGraphReversal v (not_or.mp hv).1 (not_or.mp hv).2⟩
        change ¬ (v.1.rev.rev = v.1.rev ∨ v.2.rev.rev = v.2.rev)
        simpa only [Fin.rev_rev, eq_comm] using hv)
    exact ⟨f, hf⟩

/-- **Snort on the rook's graph.** For natural numbers $n \ge 1$ and $m \ge 1$, the
second player wins Snort on the rook's graph of the $n \times m$ board (the Peaceable
Rooks game) if and only if $n$ and $m$ are both even.

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Theorem 11. -/
public theorem snortSecondPlayerWins_rookGraph_iff (n m : ℕ) (hn : 1 ≤ n)
    (hm : 1 ≤ m) : SnortSecondPlayerWins (SimpleGraph.rookGraph n m) ↔ Even n ∧ Even m := by
  refine ⟨fun h => ?_, fun h => snortSecondPlayerWins_of_isOpposable _
    (isOpposable_rookGraph_of_even h.1 h.2)⟩
  by_contra hne
  rw [not_and_or, Nat.not_even_iff_odd, Nat.not_even_iff_odd] at hne
  have hfirst := snortFirstPlayerWins_of_isAlmostOpposable _
    (isAlmostOpposable_rookGraph_of_odd hn hm hne)
  rw [SnortFirstPlayerWins] at hfirst
  rw [SnortSecondPlayerWins, hfirst] at h
  contradiction

end MetaMathlibExt
