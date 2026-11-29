/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedMuller

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# Minimum distance of q-ary Reed–Muller codes

Over a finite field with $q$ elements, Schwartz–Zippel bounds the number of agreements of two
distinct Reed–Muller words from polynomials in $m$ variables of total degree at most $d$.
With $m+1$ variables and $d < q$, a polynomial with $d$ distinct roots in the first coordinate
attains the resulting distance bound.

## References

* Venkatesan Guruswami, Atri Rudra, and Madhu Sudan, *Essential Coding Theory*,
  draft of August 26, 2025, Definition 9.1.3, Lemma 9.2.2, and Exercise 9.3.
  https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf
-/

public section

namespace Cslib.CodingTheory.ReedMuller

open MvPolynomial
open scoped ENat

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem distance_lower_bound (m d : ℕ) {u v : (Fin m → F) → F}
    (hu : u ∈ code F (Fin m) d) (hv : v ∈ code F (Fin m) d) (hne : u ≠ v) :
    (1 - (d : ℚ) / Fintype.card F) * (Fintype.card F : ℚ)^m ≤ (hammingDist u v : ℚ) := by
  obtain ⟨p, hp, hpu⟩ := mem_code_iff.mp hu
  obtain ⟨r, hr, hrv⟩ := mem_code_iff.mp hv
  have hne' : p - r ≠ 0 := by
    intro h
    have heq := sub_eq_zero.mp h
    exact hne (funext fun x ↦ (hpu x).symm.trans (heq ▸ hrv x))
  have hdegree : (p - r).totalDegree ≤ d :=
    (totalDegree_sub _ _).trans (max_le hp hr)
  let q := Fintype.card F
  let z := (Finset.univ.filter fun x ↦ u x = v x).card
  have hsz : (z : ℚ≥0) / (q : ℚ≥0)^m ≤ ((p - r).totalDegree : ℚ≥0) / q := by
    simpa only [z, q, Fintype.piFinset_univ, Finset.card_univ, eval_sub, sub_eq_zero, hpu, hrv]
      using schwartz_zippel_totalDegree hne' (Finset.univ : Finset F)
  have hsz' : (z : ℚ) / (q : ℚ)^m ≤ ((p - r).totalDegree : ℚ) / q := by
    exact_mod_cast hsz
  have hz : z + hammingDist u v = q^m := by
    simpa [z, hammingDist, q, Fintype.card_fun] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun x ↦ u x = v x)
  have hz' : (z : ℚ) + (hammingDist u v : ℚ) = (q : ℚ)^m := by exact_mod_cast hz
  have hdeg' : ((p - r).totalDegree : ℚ) ≤ d := by exact_mod_cast hdegree
  have hq : 0 < (q : ℚ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hz_le : (z : ℚ) ≤ ((d : ℚ) / q) * (q : ℚ)^m :=
    (div_le_iff₀ (pow_pos hq m)).mp (hsz'.trans (div_le_div_of_nonneg_right hdeg' hq.le))
  change (1 - (d : ℚ) / q) * (q : ℚ)^m ≤ _
  rw [sub_mul, one_mul]
  linarith only [hz', hz_le]

private theorem exists_word_at_bound (m d : ℕ) (hd : d < Fintype.card F) :
    ∃ w ∈ code F (Fin (m + 1)) d, w ≠ 0 ∧
      hammingNorm w = (Fintype.card F - d) * Fintype.card F ^ m := by
  obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F))
    (by simpa using hd.le : d ≤ (Finset.univ : Finset F).card)
  let f (a : F) : MvPolynomial (Fin (m + 1)) F := X 0 - C a
  let p := ∏ a ∈ t, f a
  let w (x : Fin (m + 1) → F) := eval x p
  have hdegree : p.totalDegree ≤ d := by
    calc
      p.totalDegree ≤ ∑ a ∈ t, (f a).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _a ∈ t, 1 := by
        apply Finset.sum_le_sum
        intro a _
        exact (totalDegree_sub_C_le (X 0) a).trans_eq (totalDegree_X 0)
      _ = d := by simp [ht]
  have hw (x : Fin (m + 1) → F) : w x ≠ 0 ↔ x 0 ∉ t := by
    simp [w, p, f, map_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  have hc : hammingNorm w = (Fintype.card F - d) * Fintype.card F ^ m := by
    let e : {x : Fin (m + 1) → F // w x ≠ 0} ≃ {a : F // a ∉ t} × (Fin m → F) :=
      { toFun := fun x ↦ (⟨x.val 0, (hw x).mp x.property⟩, Fin.tail x.val)
        invFun := fun y ↦ ⟨Fin.cons y.1.val y.2, (hw _).mpr (by simpa using y.1.property)⟩
        left_inv := fun x ↦ Subtype.ext (Fin.cons_self_tail x.val)
        right_inv := fun y ↦ Prod.ext
          (Subtype.ext (Fin.cons_zero (α := fun _ ↦ F) y.1.val y.2))
          (Fin.tail_cons (α := fun _ ↦ F) y.1.val y.2) }
    rw [hammingNorm, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod,
      Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin]
    congr 2
    rw [Fintype.card_subtype]
    simpa using ht
  refine ⟨w, mem_code_iff.mpr ⟨p, hdegree, fun _ ↦ rfl⟩, ?_, hc⟩
  apply hammingNorm_pos_iff.mp
  rw [hc]
  exact Nat.mul_pos (Nat.sub_pos_of_lt hd) (pow_pos Fintype.card_pos _)

/-- **Minimum distance of q-ary Reed–Muller codes.** Let $F$ be a finite field with $q$ elements
and decidable equality, and let $m,d$ be natural numbers. The Reed–Muller code $\mathrm{RM}_q(m,d)$
consists of evaluations on $F^m$ of all polynomials in $m$ variables of total degree at most $d$.
Two distinct words of $\mathrm{RM}_q(m,d)$ differ in at least $(1-d/q)q^m$ positions, where the
bound is rational and is nonpositive when $d \ge q$. If $d < q$, the minimum distance of
$\mathrm{RM}_q(m+1,d)$, taken in $\mathbb{N} \cup \{\infty\}$, is $(q-d)q^m$.

See Guruswami, Rudra, and Sudan, *Essential Coding Theory*, Lemma 9.2.2 and Exercise 9.3. -/
theorem distance_bounds (m d : ℕ) :
    let q := Fintype.card F
    (∀ u ∈ code F (Fin m) d, ∀ v ∈ code F (Fin m) d, u ≠ v →
      (1 - (d : ℚ) / q) * (q : ℚ)^m ≤ (hammingDist u v : ℚ)) ∧
    (d < q → (code F (Fin (m + 1)) d).minDist = ((q - d) * q^m : ℕ)) := by
  dsimp only
  refine ⟨fun _ hu _ hv hne ↦ distance_lower_bound m d hu hv hne, fun hd ↦ ?_⟩
  apply le_antisymm
  · obtain ⟨w, hw, hn, he⟩ := exists_word_at_bound m d hd
    rw [← he, LinearCode.minDist_eq_minWeight]
    exact LinearCode.minWeight_le hw hn
  · apply LinearCode.le_minDist_iff.mpr
    intro u hu v hv huv
    have hb := distance_lower_bound (m + 1) d hu hv huv
    have hq : (Fintype.card F : ℚ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card F ≠ 0)
    have hcast : (((Fintype.card F - d) * Fintype.card F ^ m : ℕ) : ℚ) =
        (1 - (d : ℚ) / Fintype.card F) * (Fintype.card F : ℚ)^(m + 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hd.le, Nat.cast_pow, pow_succ]
      field_simp
    exact_mod_cast (hcast.trans_le hb)

end Cslib.CodingTheory.ReedMuller
