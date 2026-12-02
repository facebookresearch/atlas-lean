/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
public import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCover

/-!
# Odd-multiple replacement in perfect subset-sum covers

Replacing the first entry of a perfect $2^k$-cover of an abelian group by an odd multiple
preserves the cover. For a finite indexed perfect $1$-cover, one may replace any entry, or
multiply each entry by its own odd integer, without losing perfectness.

## References

* John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power of 2*,
  Journal of Integer Sequences 28 (2025), Article 25.7.8, pp. 1–18, Theorem 10 and Lemma 11 (p. 6).
  The indexed replacements use `coverCount_reindex` from
  `MathlibExt.Combinatorics.Additive.PerfectSubsetSumCover`.
-/

namespace MetaMathlibExt

open PerfectSubsetSumCover

/-- **Replacing an entry of a perfect $2^k$-cover by an odd multiple.** Let $G$ be an abelian
group, let $k$ and $N$ be natural numbers, and let $a, b, s_1, \dots, s_N \in G$. If the family
$(a, s_1, \dots, s_N)$ is a perfect $2^k$-cover of $G$ and $b = (2j + 1)a$ for some integer $j$,
then the family $(b, s_1, \dots, s_N)$ is also a perfect $2^k$-cover of $G$.

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Lemma 11
(`jis-2025-25.7.8-lem-11`). The paper's `|G| = 2^n` and length `n + k` are not needed. -/
public theorem isPerfectMCover_cons_oddMultiple {G : Type*} [AddCommGroup G]
    [DecidableEq G] {k N : ℕ} {a b : G} {s : Fin N → G}
    (hs : IsPerfectMCover (2 ^ k) (Fin.cons a s : Fin (N + 1) → G))
    (hab : ∃ j : ℤ, b = (2 * j + 1) • a) :
    IsPerfectMCover (2 ^ k) (Fin.cons b s : Fin (N + 1) → G) := by
  obtain ⟨j, rfl⟩ := hab
  have hstep (x : G) : coverCount s (x + a) + coverCount s x = 2 ^ k := by
    simpa only [coverCount_cons, add_sub_cancel_right] using hs (x + a)
  -- Full counts at successive arguments agree, so their common tail count cancels.
  have hperiod : Function.Periodic (coverCount s) ((2 : ℤ) • a) := by
    intro x
    rw [two_zsmul, ← add_assoc]
    exact Nat.add_right_cancel (calc
      coverCount s (x + a + a) + coverCount s (x + a) = 2 ^ k := hstep (x + a)
      _ = coverCount s (x + a) + coverCount s x := (hstep x).symm
      _ = coverCount s x + coverCount s (x + a) := Nat.add_comm ..)
  intro g
  have hshift : coverCount s (g - a - (2 * j) • a) = coverCount s (g - a) := by
    simpa only [mul_comm (2 : ℤ) j, mul_zsmul] using hperiod.sub_zsmul_eq (x := g - a) j
  rw [coverCount_cons, add_zsmul, one_zsmul, sub_add_eq_sub_sub, sub_right_comm, hshift,
    ← coverCount_cons]
  exact hs g

/-- **Odd replacement in an indexed perfect cover.** In a finite indexed perfect $1$-cover
of an abelian group, replacing one entry by an odd integer multiple of itself preserves
perfectness.

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Theorem 10, (1) ⇒ (2) (p. 6),
for an indexed family (Lemma 11 with `k = 0`). The paper's `|G| = 2^n` and family length are
not needed. -/
public theorem isPerfectMCover_one_update_zsmul_odd {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup G] [DecidableEq G] {s : ι → G} (hs : IsPerfectMCover 1 s) (i : ι)
    {c : ℤ} (hc : Odd c) : IsPerfectMCover 1 (Function.update s i (c • s i)) := by
  let _ : Nonempty ι := ⟨i⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := ι)).ne'
  let e₀ : Fin (k + 1) ≃ ι := (Fintype.equivFinOfCardEq hk).symm
  let e : Fin (k + 1) ≃ ι := (Equiv.swap 0 (e₀.symm i)).trans e₀
  have he : e 0 = i := by simp [e]
  let t : Fin k → G := fun j => s (e j.succ)
  have hcons : s ∘ e = Fin.cons (s i) t := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [he]
    · simp [t]
  have hupdate : Function.update s i (c • s i) ∘ e = Fin.cons (c • s i) t := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [he]
    · have hne : e l.succ ≠ i := by
        rw [← he]
        exact fun h => Fin.succ_ne_zero _ (e.injective h)
      simp [hne, t]
  have hbase : IsPerfectMCover (2 ^ 0) (Fin.cons (s i) t) := by
    intro g
    rw [← hcons, coverCount_reindex]
    exact hs g
  have hscaled := isPerfectMCover_cons_oddMultiple hbase (b := c • s i) (by
    obtain ⟨j, hj⟩ := hc
    exact ⟨j, by rw [hj, two_mul]⟩)
  intro g
  rw [← coverCount_reindex e, hupdate]
  exact hscaled g

/-- **Odd rescaling of an indexed perfect cover.** In a finite indexed perfect $1$-cover of
an abelian group, multiplying each entry by its own odd integer preserves perfectness.

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Theorem 10 and Lemma 11 (p. 6),
by repeated odd replacement. -/
public theorem isPerfectMCover_one_zsmul {ι G : Type*} [Fintype ι] [AddCommGroup G]
    [DecidableEq G] {s : ι → G} (hs : IsPerfectMCover 1 s) (c : ι → ℤ) (hc : ∀ i, Odd (c i)) :
    IsPerfectMCover 1 (fun i => c i • s i) := by
  classical
  have h (I : Finset ι) : IsPerfectMCover 1 (fun i => if i ∈ I then c i • s i else s i) := by
    induction I using Finset.induction_on with
    | empty => simpa using hs
    | @insert i I hi hI =>
      have heq : Function.update (fun j => if j ∈ I then c j • s j else s j) i (c i • s i) =
          (fun j => if j ∈ insert i I then c j • s j else s j) := by
        funext j
        by_cases hji : j = i <;> simp [hji]
      rw [← heq]
      simpa only [hi, ite_false] using isPerfectMCover_one_update_zsmul_odd hI i (hc i)
  simpa using h Finset.univ

end MetaMathlibExt
