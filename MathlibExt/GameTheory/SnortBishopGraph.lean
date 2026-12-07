/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SnortAlmostOppositionStrategy
public import MathlibExt.GameTheory.SnortOppositionStrategy
import Mathlib.Data.Fin.Rev

/-!
# Peaceable Bishops

Reflecting an even coordinate pairs each square with a nonadjacent square.
On an odd-by-odd board, the first player opens at the centre. The half-turn pairs the squares
outside the centre and its diagonal neighbours.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Bishop's graph.** For natural numbers $n$ and $m$, the bishop's graph on the $n \times m$
board has as vertices the cells $(i, j)$ with $0 \le i < n$ and $0 \le j < m$, and two distinct
cells $(i, j)$ and $(i', j')$ are adjacent when they lie on a common diagonal, that is, when
$|i - i'| = |j - j'|$.

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Section 5 (proof of
Theorem 10). -/
def bishopGraph (n m : ℕ) : SimpleGraph (Fin n × Fin m) :=
  SimpleGraph.fromRel fun x y => |(x.1 : ℤ) - y.1| = |(x.2 : ℤ) - y.2|

instance (n m : ℕ) : DecidableRel (bishopGraph n m).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ _))

end

private theorem bishopGraph_adj_iff {n m : ℕ} {x y : Fin n × Fin m} :
    (bishopGraph n m).Adj x y ↔ x ≠ y ∧ |(x.1 : ℤ) - y.1| = |(x.2 : ℤ) - y.2| := by
  let R (v w : Fin n × Fin m) : Prop := |(v.1 : ℤ) - w.1| = |(v.2 : ℤ) - w.2|
  have hsymm : R y x ↔ R x y := by
    dsimp [R]
    rw [abs_sub_comm (y.1 : ℤ) x.1, abs_sub_comm (y.2 : ℤ) x.2]
  change (x ≠ y ∧ (R x y ∨ R y x)) ↔ x ≠ y ∧ R x y
  rw [hsymm, or_self]

private theorem intCast_finRev {n : ℕ} (x : Fin n) :
    (x.rev : ℤ) = (n : ℤ) - ((x : ℤ) + 1) := by
  simp only [Fin.val_rev, Nat.cast_sub (Nat.succ_le_of_lt x.isLt), Nat.cast_succ]

private theorem abs_finRev_sub_finRev {n : ℕ} (x y : Fin n) :
    |(x.rev : ℤ) - y.rev| = |(x : ℤ) - y| := by
  calc
    |(x.rev : ℤ) - y.rev| = |(y : ℤ) - x| := by
      rw [intCast_finRev x, intCast_finRev y]
      congr 1
      omega
    _ = _ := abs_sub_comm _ _

private theorem finRev_ne_self_of_even {n : ℕ} (hn : Even n) (x : Fin n) : x.rev ≠ x := by
  intro h
  have hx := intCast_finRev x
  rw [h] at hx
  obtain ⟨k, hk⟩ := hn
  omega

private theorem finRev_eq_self_iff_of_odd {n : ℕ} (hn : Odd n) (x : Fin n) :
    x.rev = x ↔ (x : ℕ) = n / 2 := by
  rw [← Fin.val_inj]
  have hx := intCast_finRev x
  obtain ⟨k, hk⟩ := hn
  omega

-- A reflected square is twice as far from the original square as the centre is.
private theorem abs_sub_finRev_of_center {n : ℕ} {c : Fin n} (hc : c.rev = c) (x : Fin n) :
    |(x : ℤ) - x.rev| = 2 * |(x : ℤ) - c| := by
  have h := intCast_finRev c
  rw [hc] at h
  have hd : (x : ℤ) - x.rev = 2 * ((x : ℤ) - c) := by
    rw [intCast_finRev x]
    omega
  rw [hd, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)]

private def bishopGraphCongr {n m : ℕ} (e : Equiv.Perm (Fin n)) (f : Equiv.Perm (Fin m))
    (he : ∀ x y, |(e x : ℤ) - e y| = |(x : ℤ) - y|)
    (hf : ∀ x y, |(f x : ℤ) - f y| = |(x : ℤ) - y|) : bishopGraph n m ≃g bishopGraph n m :=
  ⟨e.prodCongr f, by
    intro x y
    rw [bishopGraph_adj_iff, bishopGraph_adj_iff]
    have hne : e.prodCongr f x ≠ e.prodCongr f y ↔ x ≠ y :=
      not_congr (e.prodCongr f).injective.eq_iff
    rw [hne]
    change (x ≠ y ∧ |(e x.1 : ℤ) - e y.1| = |(f x.2 : ℤ) - f y.2|) ↔ _
    rw [he, hf]⟩

private theorem bishopGraph_isOpposable_of_even_left {n m : ℕ} (hn : Even n) :
    IsOpposable (bishopGraph n m) := by
  let f : bishopGraph n m ≃g bishopGraph n m :=
    bishopGraphCongr Fin.revPerm (Equiv.refl (Fin m)) abs_finRev_sub_finRev (fun _ _ => rfl)
  refine ⟨f, fun x => ⟨?_, fun h => finRev_ne_self_of_even hn x.1 (congrArg Prod.fst h), ?_⟩⟩
  · change (x.1.rev.rev, x.2) = x
    simp
  · change ¬ (bishopGraph n m).Adj x (x.1.rev, x.2)
    intro h
    have hzero : |(x.1 : ℤ) - x.1.rev| = 0 := by simpa using (bishopGraph_adj_iff.mp h).2
    have heq := abs_eq_zero.mp hzero
    exact finRev_ne_self_of_even hn x.1 (Fin.ext (by omega))

private theorem bishopGraph_isOpposable_of_even_right {n m : ℕ} (hm : Even m) :
    IsOpposable (bishopGraph n m) := by
  let f : bishopGraph n m ≃g bishopGraph n m :=
    bishopGraphCongr (Equiv.refl (Fin n)) Fin.revPerm (fun _ _ => rfl) abs_finRev_sub_finRev
  refine ⟨f, fun x => ⟨?_, fun h => finRev_ne_self_of_even hm x.2 (congrArg Prod.snd h), ?_⟩⟩
  · change (x.1, x.2.rev.rev) = x
    simp
  · change ¬ (bishopGraph n m).Adj x (x.1, x.2.rev)
    intro h
    have hzero : |(x.2 : ℤ) - x.2.rev| = 0 := by simpa using (bishopGraph_adj_iff.mp h).2.symm
    have heq := abs_eq_zero.mp hzero
    exact finRev_ne_self_of_even hm x.2 (Fin.ext (by omega))

private theorem bishopGraph_isAlmostOpposable_of_odd {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hno : Odd n) (hmo : Odd m) : IsAlmostOpposable (bishopGraph n m) := by
  let u : Fin n × Fin m := (⟨n / 2, by omega⟩, ⟨m / 2, by omega⟩)
  let f : bishopGraph n m ≃g bishopGraph n m :=
    bishopGraphCongr Fin.revPerm Fin.revPerm abs_finRev_sub_finRev abs_finRev_sub_finRev
  have hu₁ : u.1.rev = u.1 := (finRev_eq_self_iff_of_odd hno u.1).mpr rfl
  have hu₂ : u.2.rev = u.2 := (finRev_eq_self_iff_of_odd hmo u.2).mpr rfl
  have hfu : f u = u := Prod.ext hu₁ hu₂
  have hinv : Function.Involutive f := by
    intro x
    change (x.1.rev.rev, x.2.rev.rev) = x
    simp
  have hfixed (x : Fin n × Fin m) (hx : f x = x) : x = u :=
    Prod.ext (Fin.ext ((finRev_eq_self_iff_of_odd hno x.1).mp (congrArg Prod.fst hx)))
      (Fin.ext ((finRev_eq_self_iff_of_odd hmo x.2).mp (congrArg Prod.snd hx)))
  let S := insert u ((bishopGraph n m).neighborSet u)
  refine ⟨u, S, Set.mem_insert u _, subset_rfl, ?_⟩
  have houtside (x : Fin n × Fin m) (hx : x ∉ S) :
      f x ∉ S ∧ (bishopGraph n m)ᶜ.Adj x (f x) := by
    have hxu : x ≠ u := fun h => hx (Set.mem_insert_iff.mpr (Or.inl h))
    refine ⟨?_, ((bishopGraph n m).compl_adj x (f x)).mpr ⟨?_, ?_⟩⟩
    · intro h
      rcases Set.mem_insert_iff.mp h with he | ha
      · exact hxu (f.injective (he.trans hfu.symm))
      · have hadj : (bishopGraph n m).Adj (f u) (f x) := by
          rw [hfu]
          exact ha
        exact hx (Set.mem_insert_iff.mpr (Or.inr (f.map_adj_iff.mp hadj)))
    · exact fun h => hxu (hfixed x h.symm)
    · intro hadj
      have hd := (bishopGraph_adj_iff.mp hadj).2
      change |(x.1 : ℤ) - x.1.rev| = |(x.2 : ℤ) - x.2.rev| at hd
      rw [abs_sub_finRev_of_center hu₁, abs_sub_finRev_of_center hu₂] at hd
      have hdiag : |(x.1 : ℤ) - u.1| = |(x.2 : ℤ) - u.2| := by omega
      have hcenter : (bishopGraph n m).Adj x u := bishopGraph_adj_iff.mpr ⟨hxu, hdiag⟩
      exact hx (Set.mem_insert_iff.mpr (Or.inr hcenter.symm))
  obtain ⟨g, hg, _⟩ := (exists_compatible_opposition_iff hinv).mpr houtside
  exact ⟨g, hg⟩

/-- **Second player wins Peaceable Bishops exactly when a side is even.** For all natural numbers
$n \ge 1$ and $m \ge 1$, the second player wins Snort on the bishop's graph of the $n \times m$
board (the Peaceable Bishops game) if and only if $n$ or $m$ is even.

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Theorem 10. -/
public theorem snortSecondPlayerWins_bishopGraph_iff (n m : ℕ) (hn : 1 ≤ n)
    (hm : 1 ≤ m) : SnortSecondPlayerWins (bishopGraph n m) ↔ Even n ∨ Even m := by
  constructor
  · intro h
    by_contra! hodd
    have hfirst := snortFirstPlayerWins_of_isAlmostOpposable (bishopGraph n m)
      (bishopGraph_isAlmostOpposable_of_odd hn hm hodd.1 hodd.2)
    unfold SnortFirstPlayerWins at hfirst
    unfold SnortSecondPlayerWins at h
    rw [hfirst] at h
    contradiction
  · rintro (he | he)
    · exact snortSecondPlayerWins_of_isOpposable _ (bishopGraph_isOpposable_of_even_left he)
    · exact snortSecondPlayerWins_of_isOpposable _ (bishopGraph_isOpposable_of_even_right he)

end MetaMathlibExt
