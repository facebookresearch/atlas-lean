/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.Lattice
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Parity of transversals of Latin squares

The proof is promoted from `FormalizedPapers.Combinatorics.BestWanless2019.TransversalParity`,
this repository’s FormalizedPapers formalization of Theorem 13 in “Parity of transversals of
Latin squares” by Darcy Best and Ian M. Wanless (arXiv:1912.11230v1).
The original declaration is `FormalizedPapers.BestWanless2019.four_dvd_latin_transversal_count`.
A Latin square of order congruent to two modulo four has a number of transversals divisible by four.
-/

open scoped BigOperators

namespace LatinTransversalParity

private lemma det_column_sum {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] (A : Matrix I I R) (q : I) (k : R)
    (h : ∀ i, ∑ j, A i j = k) :
    A.det = k * (A.updateCol q (fun _ => 1)).det := by
  have hs := Matrix.det_updateCol_sum A q (fun _ => (1 : R))
  simp only [one_smul] at hs
  have he : (fun i => ∑ j, A i j) = k • (fun _ : I => (1 : R)) := by
    funext i
    simpa using h i
  rw [he, Matrix.det_updateCol_smul] at hs
  exact hs.symm

private lemma det_row_sum {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] (A : Matrix I I R) (q : I) (k : R)
    (h : ∀ j, ∑ i, A i j = k) :
    A.det = k * (A.updateRow q (fun _ => 1)).det := by
  have hs := det_column_sum A.transpose q k h
  simpa only [Matrix.det_transpose, Matrix.updateCol_transpose] using hs

private lemma det_complement_aux {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] (A : Matrix I I R) (q : I) :
    ((Matrix.of (fun i j => 1 - A i j)).updateCol q (fun _ => 1)).det =
      (-1 : R) ^ (Fintype.card I - 1) * (A.updateCol q (fun _ => 1)).det := by
  let B : Matrix I I R := (Matrix.of (fun i j => 1 - A i j)).updateCol q (fun _ => 1)
  let C : Matrix I I R := ((-1 : R) • A).updateCol q (fun _ => 1)
  have hc : C.det = B.det := by
    rw [← Matrix.det_transpose C, ← Matrix.det_transpose B]
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun j => if j = q then 0 else (-1 : R)) q
    · simp
    · intro i j
      by_cases hi : i = q
      · simp [B, C, Matrix.transpose_apply, hi]
      · simp [B, C, Matrix.transpose_apply, hi]
        ring
  rw [← hc]
  exact Matrix.det_updateCol_smul_left A q (-1) (fun _ => 1)

private lemma regular_det_pair (n : ℕ) (hn : n % 4 = 2)
    (A : Matrix (Fin n) (Fin n) (ZMod 4)) (k : ℕ)
    (hr : ∀ i, ∑ j, A i j = (k : ZMod 4))
    (hc : ∀ j, ∑ i, A i j = (k : ZMod 4)) :
    A.det + (Matrix.of (fun i j => 1 - A i j)).det = 0 := by
  have hnpos : 0 < n := by omega
  let q : Fin n := ⟨0, hnpos⟩
  have four : (4 : ZMod 4) = 0 := ZMod.natCast_self 4
  have hn4 : (n : ZMod 4) = 2 := by
    rw [← ZMod.natCast_mod n 4, hn]
    rfl
  have hnodd : Odd (n - 1) := by
    refine ⟨n / 2 - 1, ?_⟩
    omega
  have ha := det_column_sum A q (k : ZMod 4) hr
  have hb := det_column_sum (Matrix.of (fun i j => 1 - A i j))
    q (2 - k) (by intro i; simp [Finset.sum_sub_distrib, hr i, hn4])
  rw [det_complement_aux, Fintype.card_fin, hnodd.neg_one_pow] at hb
  have hdet_even : ∀ (t : ZMod 4), (t = 0 ∨ t = 2) →
      (∀ i, ∑ j, A i j = t) → (∀ j, ∑ i, A i j = t) → A.det = 0 := by
    intro t ht hrt hct
    rcases ht with rfl | rfl
    · rw [det_column_sum A q 0 hrt, zero_mul]
    · let B := A.updateCol q (fun _ => (1 : ZMod 4))
      have hB : ∀ j, ∑ i, B i j = 2 := by
        intro j
        by_cases hj : j = q
        · simp [B, hj, hn4]
        · simpa [B, Matrix.updateCol_apply, hj] using hct j
      rw [det_column_sum A q 2 hrt, det_row_sum B q 2 hB]
      rw [← mul_assoc]
      norm_num
      rw [four, zero_mul]
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk with hk | hk | hk | hk
  · have hk4 : (k : ZMod 4) = 0 := by rw [← ZMod.natCast_mod k 4, hk]; rfl
    have hA := hdet_even 0 (Or.inl rfl) (by simpa [hk4] using hr) (by simpa [hk4] using hc)
    have hC : (Matrix.of (fun i j => 1 - A i j)).det = 0 := by
      let C : Matrix (Fin n) (Fin n) (ZMod 4) := Matrix.of (fun i j => 1 - A i j)
      have cr : ∀ i, ∑ j, C i j = 2 := by intro i; simp [C, Finset.sum_sub_distrib, hr, hn4, hk4]
      have cc : ∀ j, ∑ i, C i j = 2 := by intro j; simp [C, Finset.sum_sub_distrib, hc, hn4, hk4]
      let D := C.updateCol q (fun _ => (1 : ZMod 4))
      have hD : ∀ j, ∑ i, D i j = 2 := by
        intro j
        by_cases hj : j = q
        · simp [D, hj, hn4]
        · simpa [D, Matrix.updateCol_apply, hj] using cc j
      change C.det = 0
      rw [det_column_sum C q 2 cr, det_row_sum D q 2 hD, ← mul_assoc]
      norm_num
      rw [four, zero_mul]
    rw [hA, hC, zero_add]
  · have hk4 : (k : ZMod 4) = 1 := by rw [← ZMod.natCast_mod k 4, hk]; rfl
    rw [ha, hb, hk4]
    ring
  · have hk4 : (k : ZMod 4) = 2 := by rw [← ZMod.natCast_mod k 4, hk]; rfl
    have hA := hdet_even 2 (Or.inr rfl) (by simpa [hk4] using hr) (by simpa [hk4] using hc)
    rw [hA, hb, hk4, sub_self, zero_mul, zero_add]
  · have hk4 : (k : ZMod 4) = 3 := by rw [← ZMod.natCast_mod k 4, hk]; rfl
    rw [ha, hb, hk4]
    have hnum : (3 : ZMod 4) + (2 - 3) * (-1) = 0 := by
      norm_num
      exact four
    rw [← mul_assoc, ← add_mul, hnum, zero_mul]

private def avoidMatrix {n : ℕ} (L : Fin n → Fin n → Fin n)
    (s : Finset (Fin n)) : Matrix (Fin n) (Fin n) (ZMod 4) :=
  Matrix.of fun i j => if L i j ∉ s then 1 else 0

private lemma avoidMatrix_rows {n : ℕ} (L : Fin n → Fin n → Fin n)
    (hr : ∀ i, Function.Bijective (L i)) (s : Finset (Fin n)) (i : Fin n) :
    ∑ j, avoidMatrix L s i j = (sᶜ.card : ZMod 4) := by
  change (∑ j, if L i j ∉ s then (1 : ZMod 4) else 0) = _
  rw [(hr i).sum_comp (fun x => if x ∉ s then (1 : ZMod 4) else 0)]
  simp [← Finset.mem_compl]

private lemma avoidMatrix_cols {n : ℕ} (L : Fin n → Fin n → Fin n)
    (hc : ∀ j, Function.Bijective (fun i => L i j)) (s : Finset (Fin n)) (j : Fin n) :
    ∑ i, avoidMatrix L s i j = (sᶜ.card : ZMod 4) := by
  change (∑ i, if L i j ∉ s then (1 : ZMod 4) else 0) = _
  rw [(hc j).sum_comp (fun x => if x ∉ s then (1 : ZMod 4) else 0)]
  simp [← Finset.mem_compl]

private lemma avoidMatrix_compl {n : ℕ} (L : Fin n → Fin n → Fin n)
    (s : Finset (Fin n)) :
    avoidMatrix L sᶜ = Matrix.of (fun i j => 1 - avoidMatrix L s i j) := by
  ext i j
  by_cases h : L i j ∈ s <;> simp [avoidMatrix, h]

private lemma signed_sum_formula {n : ℕ} (L : Fin n → Fin n → Fin n) :
    (∑ p : Equiv.Perm (Fin n),
      if Function.Bijective (fun i => L i (p i)) then
        ((Equiv.Perm.sign p : ℤ) : ZMod 4) else 0) =
    ∑ s : Finset (Fin n), (-1 : ZMod 4) ^ s.card * (avoidMatrix L s).det := by
  classical
  let S : Fin n → Finset (Equiv.Perm (Fin n)) :=
    fun s => Finset.univ.filter (fun p => ∀ i, L i (p i) ≠ s)
  have ht : (Finset.univ.inf (fun s => (S s)ᶜ)) =
      Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
        Function.Bijective (fun i => L i (p i))) := by
    ext p
    simp only [Finset.mem_inf, Finset.mem_univ, forall_true_left, Finset.mem_compl,
      S, Finset.mem_filter, true_and, not_forall, Classical.not_not]
    exact (Finite.surjective_iff_bijective (f := fun i => L i (p i)))
  have he := Finset.inclusion_exclusion_sum_inf_compl Finset.univ S
    (fun p => ((Equiv.Perm.sign p : ℤ) : ZMod 4))
  rw [ht, Finset.sum_filter, Finset.powerset_univ] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro s _
  have hd : (∑ p ∈ s.inf S, ((Equiv.Perm.sign p : ℤ) : ZMod 4)) =
      (avoidMatrix L s).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    simp only [Matrix.transpose_apply, avoidMatrix, Matrix.of_apply, Fintype.prod_boole,
      mul_ite, mul_one, mul_zero]
    have hh : s.inf S = Finset.univ.filter
        (fun p : Equiv.Perm (Fin n) => ∀ i, L i (p i) ∉ s) := by
      ext p
      simp only [Finset.mem_inf, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h i hi
        exact h _ hi i rfl
      · intro h a ha i heq
        exact h i (heq ▸ ha)
    rw [hh, Finset.sum_filter]
  rw [hd, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

private lemma signed_sum_zero {n : ℕ} (hn : n % 4 = 2)
    (L : Fin n → Fin n → Fin n)
    (hr : ∀ i, Function.Bijective (L i))
    (hc : ∀ j, Function.Bijective (fun i => L i j)) :
    (∑ p : Equiv.Perm (Fin n),
      if Function.Bijective (fun i => L i (p i)) then
        ((Equiv.Perm.sign p : ℤ) : ZMod 4) else 0) = 0 := by
  rw [signed_sum_formula]
  have hne : 0 < n := by omega
  have hnev : Even n := by
    exact ⟨n / 2, by omega⟩
  apply Finset.sum_involution (fun s _ => sᶜ)
  · intro s _
    have hsign : (-1 : ZMod 4) ^ sᶜ.card = (-1 : ZMod 4) ^ s.card := by
      apply neg_one_pow_congr
      rw [Finset.card_compl, Fintype.card_fin,
        Nat.even_sub (by simpa using Finset.card_le_univ s)]
      simp [hnev]
    rw [hsign, ← mul_add, avoidMatrix_compl,
      regular_det_pair n hn (avoidMatrix L s) sᶜ.card
        (avoidMatrix_rows L hr s) (avoidMatrix_cols L hc s), mul_zero]
  · intro s _ _ heq
    let q : Fin n := ⟨0, hne⟩
    have hq : q ∈ sᶜ ↔ q ∈ s := by rw [heq]
    rw [Finset.mem_compl] at hq
    exact iff_not_self hq.symm
  · intro s _
    exact compl_compl s
  · intro s _
    exact Finset.mem_univ _

private noncomputable def weightedCount {n : ℕ} (L : Fin n → Fin n → Fin n)
    (w : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ZMod 4) : ZMod 4 := by
  classical
  exact ∑ p, ∑ q, if ∀ i, L i (p i) = q i then w p q else 0

private lemma weightedCount_first {n : ℕ} (L : Fin n → Fin n → Fin n)
    (w : Equiv.Perm (Fin n) → ZMod 4) :
    weightedCount L (fun p _ => w p) =
      ∑ p : Equiv.Perm (Fin n),
        if Function.Bijective (fun i => L i (p i)) then w p else 0 := by
  classical
  unfold weightedCount
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : Function.Bijective (fun i => L i (p i))
  · let q₀ : Equiv.Perm (Fin n) := Equiv.ofBijective (fun i => L i (p i)) hp
    have he : ∀ q : Equiv.Perm (Fin n), (∀ i, L i (p i) = q i) ↔ q = q₀ := by
      intro q
      constructor
      · intro h
        apply Equiv.ext
        intro i
        exact (h i).symm
      · rintro rfl i
        rfl
    simp only [he, hp, ite_true]
    simp
  · have he : ∀ q : Equiv.Perm (Fin n), ¬ (∀ i, L i (p i) = q i) := by
      intro q h
      apply hp
      have hf : (fun i => L i (p i)) = q := funext h
      rw [hf]
      exact q.bijective
    simp only [hp, ite_false, he, Finset.sum_const_zero]

private lemma weightedCount_one {n : ℕ} (L : Fin n → Fin n → Fin n) :
    weightedCount L (fun _ _ => 1) =
      (Nat.card {p : Equiv.Perm (Fin n) //
        Function.Bijective (fun i => L i (p i))} : ZMod 4) := by
  classical
  rw [weightedCount_first, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

private lemma weightedCount_row_zero {n : ℕ} (hn : n % 4 = 2)
    (L : Fin n → Fin n → Fin n)
    (hr : ∀ i, Function.Bijective (L i))
    (hc : ∀ j, Function.Bijective (fun i => L i j)) :
    weightedCount L (fun p _ => ((Equiv.Perm.sign p : ℤ) : ZMod 4)) = 0 := by
  rw [weightedCount_first]
  exact signed_sum_zero hn L hr hc

private noncomputable def rowInverse {n : ℕ} (L : Fin n → Fin n → Fin n)
    (hr : ∀ i, Function.Bijective (L i)) : Fin n → Fin n → Fin n :=
  fun i => (Equiv.ofBijective (L i) (hr i)).symm

private lemma rowInverse_iff {n : ℕ} (L : Fin n → Fin n → Fin n)
    (hr : ∀ i, Function.Bijective (L i)) (i j s : Fin n) :
    rowInverse L hr i s = j ↔ L i j = s := by
  exact (Equiv.symm_apply_eq (Equiv.ofBijective (L i) (hr i))).trans eq_comm

private lemma rowInverse_rows {n : ℕ} (L : Fin n → Fin n → Fin n)
    (hr : ∀ i, Function.Bijective (L i)) (i : Fin n) :
    Function.Bijective (rowInverse L hr i) :=
  (Equiv.ofBijective (L i) (hr i)).symm.bijective

private lemma rowInverse_cols {n : ℕ} (L : Fin n → Fin n → Fin n)
    (hr : ∀ i, Function.Bijective (L i))
    (hc : ∀ j, Function.Bijective (fun i => L i j)) (s : Fin n) :
    Function.Bijective (fun i => rowInverse L hr i s) := by
  apply Finite.injective_iff_bijective.mp
  intro i j hij
  apply (hc (rowInverse L hr i s)).1
  have hi := (rowInverse_iff L hr i (rowInverse L hr i s) s).mp rfl
  have hj := (rowInverse_iff L hr j (rowInverse L hr j s) s).mp rfl
  dsimp only at hij ⊢
  rw [hi, hij, hj]

private lemma weightedCount_symbol_zero {n : ℕ} (hn : n % 4 = 2)
    (L : Fin n → Fin n → Fin n)
    (hr : ∀ i, Function.Bijective (L i))
    (hc : ∀ j, Function.Bijective (fun i => L i j)) :
    weightedCount L (fun _ q => ((Equiv.Perm.sign q : ℤ) : ZMod 4)) = 0 := by
  classical
  have hz := weightedCount_row_zero hn (rowInverse L hr)
    (rowInverse_rows L hr) (rowInverse_cols L hr hc)
  rw [weightedCount] at hz ⊢
  rw [Finset.sum_comm]
  convert hz using 1
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  simp only [rowInverse_iff]

private lemma weightedCount_column_zero {n : ℕ} (hn : n % 4 = 2)
    (L : Fin n → Fin n → Fin n)
    (hr : ∀ i, Function.Bijective (L i))
    (hc : ∀ j, Function.Bijective (fun i => L i j)) :
    weightedCount L (fun p q => ((Equiv.Perm.sign (q * p⁻¹) : ℤ) : ZMod 4)) = 0 := by
  classical
  have hz := weightedCount_symbol_zero hn (fun j i => L i j) hc hr
  have he : weightedCount L (fun p q => ((Equiv.Perm.sign (q * p⁻¹) : ℤ) : ZMod 4)) =
      weightedCount (fun j i => L i j) (fun _ q => ((Equiv.Perm.sign q : ℤ) : ZMod 4)) := by
    unfold weightedCount
    apply Fintype.sum_bijective (fun p : Equiv.Perm (Fin n) => p⁻¹)
      inv_involutive.bijective
    intro p
    apply Fintype.sum_equiv (Equiv.mulRight p⁻¹)
    intro q
    have hiff : (∀ i, L i (p i) = q i) ↔
        (∀ j, L (p⁻¹ j) j = (q * p⁻¹) j) := by
      constructor
      · intro h j
        simpa using h (p⁻¹ j)
      · intro h i
        simpa using h (p i)
    simp only [Equiv.coe_mulRight, hiff]
    rfl
  rw [he, hz]

private lemma three_signs {n : ℕ} (p q : Equiv.Perm (Fin n)) :
    (1 : ZMod 4) + ((Equiv.Perm.sign p : ℤ) : ZMod 4) +
      ((Equiv.Perm.sign q : ℤ) : ZMod 4) +
      ((Equiv.Perm.sign (q * p⁻¹) : ℤ) : ZMod 4) = 0 := by
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]
  have hp := Int.isUnit_eq_one_or (Equiv.Perm.sign p).isUnit
  have hq := Int.isUnit_eq_one_or (Equiv.Perm.sign q).isUnit
  rcases hp with hp | hp <;> rcases hq with hq | hq <;>
    rw [hp, hq] <;> norm_num
  exact ZMod.natCast_self 4

private lemma weightedCount_add {n : ℕ} (L : Fin n → Fin n → Fin n)
    (w v : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ZMod 4) :
    weightedCount L (fun p q => w p q + v p q) = weightedCount L w + weightedCount L v := by
  classical
  unfold weightedCount
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : ∀ i, L i (p i) = q i <;> simp [h]

/--
The number of transversals of a Latin square whose order is two modulo four
is divisible by four (Best–Wanless, Theorem 13).

A diagonal is represented by its row-to-column permutation `p`. The condition
that `r ↦ L r (p r)` is bijective says exactly that the diagonal uses every
symbol once, so the subtype cardinality counts each transversal once.
-/
public theorem _root_.Equiv.Perm.four_dvd_card_latin_transversals {n : ℕ} (L : Fin n → Fin n → Fin n)
    (hn : n % 4 = 2)
    (hrow : ∀ r, Function.Bijective (L r))
    (hcol : ∀ c, Function.Bijective (fun r => L r c)) :
    4 ∣ Nat.card {p : Equiv.Perm (Fin n) //
      Function.Bijective (fun r => L r (p r))} := by
  apply (ZMod.natCast_eq_zero_iff _ 4).mp
  rw [← weightedCount_one L]
  have hz : weightedCount L (fun p q =>
      1 + ((Equiv.Perm.sign p : ℤ) : ZMod 4) +
        ((Equiv.Perm.sign q : ℤ) : ZMod 4) +
        ((Equiv.Perm.sign (q * p⁻¹) : ℤ) : ZMod 4)) = 0 := by
    unfold weightedCount
    simp only [three_signs, ite_self, Finset.sum_const_zero]
  rw [weightedCount_add, weightedCount_add, weightedCount_add,
    weightedCount_row_zero hn L hrow hcol, weightedCount_symbol_zero hn L hrow hcol,
    weightedCount_column_zero hn L hrow hcol, add_zero, add_zero, add_zero] at hz
  exact hz

end LatinTransversalParity
