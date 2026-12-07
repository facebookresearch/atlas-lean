/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Grone–Merris theorem for graph Laplacians

The decreasing Laplacian spectrum of a finite simple graph is majorized by the conjugate
of its degree sequence. The proof uses a variational estimate for split graphs and an
induction on prefix length and edge count.

Reference: H. Bai, *The Grone-Merris Conjecture*, Trans. Amer. Math. Soc. 363 (2011),
4463–4474, <https://doi.org/10.1090/S0002-9947-2011-05393-6>.

The proof is adapted from the existing formalization in
`FormalizedPapers/Combinatorics/Bai2009/GroneMerrisConjecture.lean`.
-/

namespace SimpleGraph

open Finset Matrix
open scoped BigOperators

noncomputable section

namespace SpectralBounds

/-! ### Ordered prefix sums -/

private def firstSum {n : ℕ} (f : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i with i.val < k, f i

private lemma firstSum_zero {n : ℕ} (f : Fin n → ℝ) : firstSum f 0 = 0 := by
  simp [firstSum]

private lemma firstSum_all {n : ℕ} (f : Fin n → ℝ) : firstSum f n = ∑ i, f i := by
  simp [firstSum]

private lemma firstSum_succ {n : ℕ} (f : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    firstSum f (k + 1) = firstSum f k + f ⟨k, hk⟩ := by
  have hset : (univ.filter fun i : Fin n => i.val < k + 1) =
      insert ⟨k, hk⟩ (univ.filter fun i : Fin n => i.val < k) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [firstSum, hset, sum_insert]
  · rw [add_comm]
    rfl
  · simp

private lemma firstSum_mono {n : ℕ} {f g : Fin n → ℝ} (h : ∀ i, f i ≤ g i) (k : ℕ) :
    firstSum f k ≤ firstSum g k := by
  exact sum_le_sum fun i _ => h i

private lemma firstSum_castSucc {m k : ℕ} (f : Fin (m + 1) → ℝ) (hk : k ≤ m) :
    firstSum f k = ∑ i : Fin m with i.val < k, f i.castSucc := by
  simp only [firstSum, sum_filter]
  rw [Fin.sum_univ_castSucc]
  simp [not_lt_of_ge hk]

private lemma firstSum_complement_identity {m k : ℕ} {f g : Fin (m + 1) → ℝ}
    (hk : k ≤ m) (hf : f (Fin.last m) = 0) (a : ℝ)
    (h : ∀ i : Fin m, g i.castSucc = a - f i.rev.castSucc) :
    firstSum g (m - k) = (m - k : ℕ) * a - (∑ i, f i) + firstSum f k := by
  rw [firstSum_castSucc g (Nat.sub_le ..)]
  simp only [h, sum_sub_distrib, sum_const, nsmul_eq_mul,
    Fin.card_filter_val_lt, min_eq_right (Nat.sub_le m k)]
  have hr : (∑ i : Fin m with i.val < m - k, f i.rev.castSucc) =
      ∑ i : Fin m with k ≤ i.val, f i.castSucc := by
    apply sum_bij (fun i _ => i.rev)
    · intro i hi
      simp only [mem_filter, mem_univ, true_and, Fin.val_rev] at hi ⊢
      have := i.isLt
      omega
    · intro i hi j hj hij
      exact Fin.rev_injective hij
    · intro i hi
      refine ⟨i.rev, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and, Fin.val_rev] at hi ⊢
      have := i.isLt
      omega
    · intro i hi
      rfl
  have hsum : (∑ i : Fin m with k ≤ i.val, f i.castSucc) +
      (∑ i : Fin m with i.val < k, f i.castSucc) = ∑ i, f i := by
    rw [Fin.sum_univ_castSucc, hf, add_zero]
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : k ≤ i.val <;> simp [hi, Nat.lt_of_not_ge, not_lt_of_ge]
  rw [hr, firstSum_castSucc f hk]
  linarith

private lemma firstSum_le_of_weights {n : ℕ} {f w : Fin n → ℝ} (hf : Antitone f)
    {k : ℕ} (hk : k ≤ n) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hw : ∑ i, w i = k) : ∑ i, f i * w i ≤ firstSum f k := by
  by_cases hkn : k = n
  · subst k
    have hall : ∀ i, w i = 1 := by
      have hz : ∑ i, (1 - w i) = 0 := by simp [sum_sub_distrib, hw]
      have hh := (sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (hw1 i)).mp hz
      intro i
      exact sub_eq_zero.mp (hh i (mem_univ i)) |>.symm
    simp [hall, firstSum_all]
  have hkn : k < n := lt_of_le_of_ne hk hkn
  let t := f ⟨k, hkn⟩
  have hterm (i : Fin n) : (f i - t) * w i ≤ if i.val < k then f i - t else 0 := by
    by_cases hi : i.val < k
    · rw [ite_eq_left hi]
      exact mul_le_of_le_one_right (sub_nonneg.mpr (hf (by exact Nat.le_of_lt hi))) (hw1 i)
    · rw [ite_eq_right hi]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf (by exact Nat.le_of_not_gt hi))) (hw0 i)
  have hcard : (univ.filter fun i : Fin n => i.val < k).card = k := by
    rw [Fin.card_filter_val_lt, min_eq_right hk]
  have hh := sum_le_sum (fun i (_ : i ∈ univ) => hterm i)
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, hw, sum_ite, sum_const_zero,
    add_zero, sum_sub_distrib, sum_const, nsmul_eq_mul, hcard] at hh
  dsimp [firstSum]
  linarith

/-! ### Variational bounds via ordered eigenvalues and orthonormal bases -/

section Euclidean

-- A chosen Mathlib eigensystem, bundled to allow changes of orthonormal basis.
private structure Resolution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : E →ₗ[ℝ] E) (n : ℕ) where
  value : Fin n → ℝ
  basis : OrthonormalBasis (Fin n) ℝ E
  decreasing : Antitone value
  apply_basis : ∀ i, T (basis i) = value i • basis i

private def Resolution.ofSymmetric
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank ℝ E = n) : Resolution T n where
  value := hT.eigenvalues hn
  basis := hT.eigenvectorBasis hn
  decreasing := hT.eigenvalues_antitone hn
  apply_basis := hT.apply_eigenvectorBasis hn

private def quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (x : E) : ℝ := inner ℝ x (T x)

private lemma quad_resolution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →ₗ[ℝ] E} {n : ℕ} (r : Resolution T n) (x : E) :
    quad T x = ∑ i, r.value i * (inner ℝ (r.basis i) x) ^ 2 := by
  unfold quad
  conv_lhs => arg 3; rw [← r.basis.sum_repr' x, map_sum]
  simp only [map_smul, r.apply_basis, inner_sum, inner_smul_right, smul_smul]
  apply sum_congr rfl
  intro i _
  rw [real_inner_comm x (r.basis i)]
  ring

private lemma basis_weights {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (b c : OrthonormalBasis (Fin n) ℝ E) {k : ℕ} (hk : k ≤ n) :
    let w := fun j => ∑ i with i.val < k, (inner ℝ (b j) (c i)) ^ 2
    (∀ j, 0 ≤ w j) ∧ (∀ j, w j ≤ 1) ∧ ∑ j, w j = k := by
  dsimp only
  refine ⟨fun j => sum_nonneg fun i _ => sq_nonneg _, ?_, ?_⟩
  · intro j
    calc
      _ ≤ ∑ i, (inner ℝ (b j) (c i)) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sq_nonneg _)
      _ = 1 := by rw [c.sum_sq_inner_left, b.orthonormal.1 j]; norm_num
  · rw [sum_comm]
    have hb (i : Fin n) : ∑ j, (inner ℝ (b j) (c i)) ^ 2 = 1 := by
      rw [b.sum_sq_inner_right, c.orthonormal.1 i]
      norm_num
    simp only [hb, sum_const, nsmul_eq_mul, mul_one]
    rw [Fin.card_filter_val_lt, min_eq_right hk]

private lemma energy_basis_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →ₗ[ℝ] E} {n : ℕ} (r : Resolution T n)
    (b : OrthonormalBasis (Fin n) ℝ E) {k : ℕ} (hk : k ≤ n) :
    (∑ i with i.val < k, quad T (b i)) ≤ firstSum r.value k := by
  simp_rw [quad_resolution r]
  rw [sum_comm]
  simp_rw [← mul_sum]
  obtain ⟨h0, h1, hs⟩ := basis_weights r.basis b hk
  exact firstSum_le_of_weights r.decreasing hk h0 h1 hs

private lemma quad_basis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →ₗ[ℝ] E} {n : ℕ} (r : Resolution T n) (i : Fin n) :
    quad T (r.basis i) = r.value i := by
  simp [quad, r.apply_basis, inner_smul_right,
    r.basis.orthonormal.1 i]

private lemma firstSum_le_of_quad_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T U : E →ₗ[ℝ] E} {n : ℕ}
    (r : Resolution T n) (s : Resolution U n) (h : ∀ x, quad T x ≤ quad U x)
    {k : ℕ} (hk : k ≤ n) : firstSum r.value k ≤ firstSum s.value k := by
  calc
    _ = ∑ i with i.val < k, quad T (r.basis i) := by simp [quad_basis, firstSum]
    _ ≤ ∑ i with i.val < k, quad U (r.basis i) := sum_le_sum fun i _ => h _
    _ ≤ _ := energy_basis_le s r.basis hk

private lemma energy_basis_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →ₗ[ℝ] E} {n : ℕ} (r : Resolution T n)
    (b : OrthonormalBasis (Fin n) ℝ E) :
    ∑ i, quad T (b i) = ∑ i, r.value i := by
  simp_rw [quad_resolution r]
  rw [sum_comm]
  simp_rw [← mul_sum, b.sum_sq_inner_left, r.basis.orthonormal.1, one_pow, mul_one]

private def basisSpan {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Type*} [Fintype D] (b : OrthonormalBasis D ℝ E) (s : Finset D) :
    Submodule ℝ E := Submodule.span ℝ (b '' (s : Set D))

private lemma finrank_basisSpan {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Type*} [Fintype D] (b : OrthonormalBasis D ℝ E)
    (s : Finset D) : Module.finrank ℝ (basisSpan b s) = s.card := by
  have hr : Set.range (fun i : s => b i) = b '' (s : Set D) := by
    ext x
    simp
  rw [basisSpan, ← hr]
  have hli : LinearIndependent ℝ (fun i : s => b i) := by
    simpa only [Function.comp_def, OrthonormalBasis.coe_toBasis] using
      b.toBasis.linearIndependent.comp (fun i : s => (i : D)) Subtype.val_injective
  simpa using finrank_span_eq_card hli

private lemma basisSpan_inner_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Type*} [Fintype D] (b : OrthonormalBasis D ℝ E)
    {s : Finset D} {x : E} (hx : x ∈ basisSpan b s) {i : D} (hi : i ∉ s) :
    inner ℝ (b i) x = 0 := by
  have h := b.toBasis.repr_support_subset_of_mem_span (s : Set D) hx
  have hz : b.toBasis.repr x i = 0 := by
    by_contra hne
    exact hi (h (Finsupp.mem_support_iff.mpr hne))
  simpa [b.coe_toBasis_repr_apply, b.repr_apply_apply] using hz

private lemma quad_ge_on_basisSpan {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →ₗ[ℝ] E} {n : ℕ} (r : Resolution T n)
    {s : Finset (Fin n)} {a : ℝ} (ha : ∀ i ∈ s, a ≤ r.value i)
    {x : E} (hx : x ∈ basisSpan r.basis s) : a * ‖x‖ ^ 2 ≤ quad T x := by
  rw [quad_resolution r, ← r.basis.sum_sq_inner_right x, mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ s
  · exact mul_le_mul_of_nonneg_right (ha i hi) (sq_nonneg _)
  · simp [basisSpan_inner_zero r.basis hx hi]

private lemma quad_le_on_basisSpan {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →ₗ[ℝ] E} {n : ℕ} (r : Resolution T n)
    {s : Finset (Fin n)} {a : ℝ} (ha : ∀ i ∈ s, r.value i ≤ a)
    {x : E} (hx : x ∈ basisSpan r.basis s) : quad T x ≤ a * ‖x‖ ^ 2 := by
  rw [quad_resolution r, ← r.basis.sum_sq_inner_right x, mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ s
  · exact mul_le_mul_of_nonneg_right (ha i hi) (sq_nonneg _)
  · simp [basisSpan_inner_zero r.basis hx hi]

private lemma exists_common_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S U : Submodule ℝ E)
    (h : Module.finrank ℝ E < Module.finrank ℝ S + Module.finrank ℝ U) :
    ∃ x : E, x ∈ S ∧ x ∈ U ∧ x ≠ 0 := by
  have hi : S ⊓ U ≠ ⊥ := by
    intro hz
    have hh := S.finrank_sup_add_finrank_inf_eq U
    rw [hz, finrank_bot, add_zero] at hh
    have := (S ⊔ U).finrank_le
    omega
  obtain ⟨x, hx, hne⟩ := (S ⊓ U).ne_bot_iff.mp hi
  exact ⟨x, hx.1, hx.2, hne⟩

private lemma value_ge_of_subspace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} {n : ℕ} (r : Resolution T n)
    (hn : Module.finrank ℝ E = n) (S : Submodule ℝ E) (i : Fin n) {a : ℝ}
    (hd : i.val < Module.finrank ℝ S)
    (hS : ∀ x ∈ S, a * ‖x‖ ^ 2 ≤ quad T x) : a ≤ r.value i := by
  let s : Finset (Fin n) := univ.filter fun j => i.val ≤ j.val
  have hc : s.card = n - i.val := by
    have hs : s = (univ.filter fun j : Fin n => j.val < i.val)ᶜ := by
      ext j
      simp [s, not_lt]
    rw [hs, card_compl, Fintype.card_fin, Fin.card_filter_val_lt,
      min_eq_right (Nat.le_of_lt i.isLt)]
  obtain ⟨x, hxS, hxU, hx0⟩ := exists_common_ne_zero S (basisSpan r.basis s) (by
    rw [hn, finrank_basisSpan, hc]
    omega)
  have hu := quad_le_on_basisSpan r (s := s) (a := r.value i)
    (fun j hj => r.decreasing ((mem_filter.mp hj).2)) hxU
  have hh := le_trans (hS x hxS) hu
  exact (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx0))).mp hh

private lemma value_le_of_subspace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} {n : ℕ} (r : Resolution T n)
    (hn : Module.finrank ℝ E = n) (S : Submodule ℝ E) (i : Fin n) {a : ℝ}
    (hd : n - i.val ≤ Module.finrank ℝ S)
    (hS : ∀ x ∈ S, quad T x ≤ a * ‖x‖ ^ 2) : r.value i ≤ a := by
  let s : Finset (Fin n) := univ.filter fun j => j.val < i.val + 1
  have hc : s.card = i.val + 1 := by
    rw [Fin.card_filter_val_lt, min_eq_right (Nat.succ_le_iff.mpr i.isLt)]
  obtain ⟨x, hxS, hxU, hx0⟩ := exists_common_ne_zero S (basisSpan r.basis s) (by
    rw [hn, finrank_basisSpan, hc]
    omega)
  have hu := quad_ge_on_basisSpan r (s := s) (a := r.value i)
    (fun j hj => r.decreasing (Nat.le_of_lt_succ (mem_filter.mp hj).2)) hxU
  have hh := le_trans hu (hS x hxS)
  exact (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx0))).mp hh

private lemma value_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T U : E →ₗ[ℝ] E} {n : ℕ}
    (r : Resolution T n) (s : Resolution U n) (hn : Module.finrank ℝ E = n)
    (h : ∀ x, quad T x ≤ quad U x) (i : Fin n) : r.value i ≤ s.value i := by
  let S := basisSpan r.basis (univ.filter fun j : Fin n => j.val < i.val + 1)
  apply value_ge_of_subspace s hn S i
  · dsimp [S]
    rw [finrank_basisSpan, Fin.card_filter_val_lt, min_eq_right (Nat.succ_le_iff.mpr i.isLt)]
    omega
  · intro x hx
    apply le_trans (quad_ge_on_basisSpan r ?_ hx) (h x)
    intro j hj
    exact r.decreasing (Nat.le_of_lt_succ (mem_filter.mp hj).2)

private lemma value_pos_of_strict_subspace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} {n : ℕ} (r : Resolution T n)
    (hn : Module.finrank ℝ E = n) (S : Submodule ℝ E) (i : Fin n) {a : ℝ}
    (hd : i.val < Module.finrank ℝ S)
    (hS : ∀ x ∈ S, x ≠ 0 → a * ‖x‖ ^ 2 < quad T x) : a < r.value i := by
  let s : Finset (Fin n) := univ.filter fun j => i.val ≤ j.val
  have hc : s.card = n - i.val := by
    have hs : s = (univ.filter fun j : Fin n => j.val < i.val)ᶜ := by
      ext j
      simp [s, not_lt]
    rw [hs, card_compl, Fintype.card_fin, Fin.card_filter_val_lt,
      min_eq_right (Nat.le_of_lt i.isLt)]
  obtain ⟨x, hxS, hxU, hx0⟩ := exists_common_ne_zero S (basisSpan r.basis s) (by
    rw [hn, finrank_basisSpan, hc]
    omega)
  have hu := quad_le_on_basisSpan r (s := s) (a := r.value i)
    (fun j hj => r.decreasing ((mem_filter.mp hj).2)) hxU
  have hh := lt_of_lt_of_le (hS x hxS hx0) hu
  exact (mul_lt_mul_iff_left₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx0))).mp hh

private lemma resolution_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →ₗ[ℝ] E} {n : ℕ} (r : Resolution T n) :
    LinearMap.trace ℝ E T = ∑ i, r.value i := by
  rw [LinearMap.trace_eq_sum_inner T r.basis]
  exact sum_congr rfl fun i _ => quad_basis r i

private lemma firstSum_le_add_total_difference {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T U : E →ₗ[ℝ] E} {n : ℕ}
    (r : Resolution T n) (s : Resolution U n) (h : ∀ x, quad T x ≤ quad U x)
    {k : ℕ} (hk : k ≤ n) :
    firstSum s.value k ≤ firstSum r.value k + (∑ i, s.value i) - ∑ i, r.value i := by
  have hd : (∑ i with i.val < k, (quad U (s.basis i) - quad T (s.basis i))) ≤
      ∑ i, (quad U (s.basis i) - quad T (s.basis i)) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => sub_nonneg.mpr (h _))
  simp only [sum_sub_distrib] at hd
  rw [energy_basis_sum s, energy_basis_sum r] at hd
  simp only [quad_basis] at hd
  change firstSum s.value k - _ ≤ _ at hd
  have hh := energy_basis_le r s.basis hk
  linarith

private def Resolution.transport {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {T : E →ₗ[ℝ] E} {U : F →ₗ[ℝ] F} {n : ℕ} (r : Resolution T n)
    (e : E ≃ₗᵢ[ℝ] F) (he : ∀ x, U (e x) = e (T x)) : Resolution U n where
  value := r.value
  basis := r.basis.map e
  decreasing := r.decreasing
  apply_basis := fun i => by simpa [r.apply_basis] using he (r.basis i)

private lemma resolution_ext {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} {n : ℕ} (r s : Resolution T n)
    (hn : Module.finrank ℝ E = n) : r.value = s.value := by
  funext i
  exact le_antisymm (value_mono r s hn (fun _ => le_rfl) i)
    (value_mono s r hn (fun _ => le_rfl) i)

private lemma extend_resolution_kernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    {z : E} (hz : ‖z‖ = 1) (hTz : T z = 0)
    {m : ℕ} (hn : Module.finrank ℝ E = m + 1)
    (hp : ∀ x, 0 ≤ quad T x) :
    ∃ r : Resolution T (m + 1), r.basis (Fin.last m) = z ∧ r.value (Fin.last m) = 0 ∧
      ∀ i : Fin m, inner ℝ z (r.basis i.castSucc) = 0 := by
  let S := (Submodule.span ℝ {z})ᗮ
  have hz0 : z ≠ 0 := by
    intro hh
    simp [hh] at hz
  have hs : Module.finrank ℝ S = m := by
    dsimp [S]
    have hd := (Submodule.span ℝ {z}).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hz0, hn] at hd
    omega
  have hi : ∀ x ∈ S, T x ∈ S := by
    intro x hx
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx ⊢
    rw [← hT z x, hTz, inner_zero_left]
  let u := Resolution.ofSymmetric (hT.restrict_invariant hi) hs
  let v : Fin (m + 1) → E := Fin.snoc (fun i : Fin m => (u.basis i : E)) z
  let f : Fin (m + 1) → ℝ := Fin.snoc u.value 0
  have hu (i : Fin m) : T (u.basis i : E) = u.value i • (u.basis i : E) := by
    exact congrArg Subtype.val (u.apply_basis i)
  have hf0 (i : Fin m) : 0 ≤ u.value i := by
    have hh := hp (u.basis i : E)
    have hu1 : ‖(u.basis i : E)‖ = 1 := u.basis.orthonormal.1 i
    simpa [quad, hu, inner_smul_right, hu1] using hh
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · simpa [v] using (orthonormal_iff_ite.mp u.basis.orthonormal i j)
      · have hj := (u.basis i).2
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hj
        simpa [v] using hj
    · obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · have hj := (u.basis j).2
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hj
        simpa [v, Fin.ne_of_gt (Fin.castSucc_lt_last j)] using hj
      · simp [v, hz]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    apply le_of_eq
    apply Eq.symm
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin, hn]
  let b := OrthonormalBasis.mk horth hspan
  have hb : ∀ i, b i = v i := fun i => congrFun (OrthonormalBasis.coe_mk horth hspan) i
  have hf : Antitone f := by
    intro i j hij
    obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · simpa only [f, Fin.snoc_castSucc] using u.decreasing (by simpa using hij)
      · simpa only [f, Fin.snoc_last, Fin.snoc_castSucc] using hf0 i
    · have hj : j = Fin.last m := le_antisymm j.le_last hij
      subst j
      exact le_rfl
  let r : Resolution T (m + 1) :=
    { value := f
      basis := b
      decreasing := hf
      apply_basis := by
        intro i
        rw [hb]
        obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
        · simpa [v, f] using hu i
        · simp [v, f, hTz] }
  refine ⟨r, ?_, ?_, ?_⟩
  · change b (Fin.last m) = z
    rw [hb]
    simp [v]
  · simp [r, f]
  · intro i
    change inner ℝ z (b i.castSucc) = 0
    rw [hb]
    simpa [v] using (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (u.basis i).2)

private lemma complement_resolution
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T U : E →ₗ[ℝ] E} {m : ℕ} (hn : Module.finrank ℝ E = m + 1)
    (hT : T.IsSymmetric) {z : E} (hz : ‖z‖ = 1) (hTz : T z = 0) (hUz : U z = 0)
    (hp : ∀ x, 0 ≤ quad T x) (hq : ∀ x, 0 ≤ quad U x) (a : ℝ)
    (hcomp : ∀ x, inner ℝ z x = 0 → U x = a • x - T x) :
    ∃ (r : Resolution T (m + 1)) (s : Resolution U (m + 1)),
      r.value (Fin.last m) = 0 ∧ s.value (Fin.last m) = 0 ∧
      ∀ i : Fin m, s.value i.castSucc = a - r.value i.rev.castSucc := by
  obtain ⟨r, hrz, hr0, hr⟩ := extend_resolution_kernel hT hz hTz hn hp
  let v : Fin (m + 1) → E := Fin.snoc (fun i : Fin m => r.basis i.rev.castSucc) z
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · simpa [v] using (orthonormal_iff_ite.mp r.basis.orthonormal i.rev.castSucc j.rev.castSucc)
      · simp [v, ← hrz]
    · obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · simp [v, ← hrz, Fin.ne_of_gt (Fin.castSucc_lt_last j), Fin.ne_of_gt (Fin.castSucc_lt_last j.rev)]
      · simp [v, hz]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    apply le_of_eq
    apply Eq.symm
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin, hn]
  let b := OrthonormalBasis.mk hv hspan
  have hb : ∀ i, b i = v i := fun i => congrFun (OrthonormalBasis.coe_mk hv hspan) i
  have he (i : Fin m) : U (r.basis i.rev.castSucc) =
      (a - r.value i.rev.castSucc) • r.basis i.rev.castSucc := by
    rw [hcomp _ (hr i.rev), r.apply_basis, sub_smul]
  have hn0 (i : Fin m) : 0 ≤ a - r.value i.rev.castSucc := by
    have hh := hq (r.basis i.rev.castSucc)
    simpa [quad, he, inner_smul_right, r.basis.orthonormal.1] using hh
  let f : Fin (m + 1) → ℝ := Fin.snoc (fun i : Fin m => a - r.value i.rev.castSucc) 0
  have hf : Antitone f := by
    intro i j hij
    obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · have hij' : i ≤ j := by simpa using hij
        simpa only [f, Fin.snoc_castSucc] using
          sub_le_sub_left (r.decreasing (by simpa using Fin.rev_le_rev.mpr hij')) a
      · simpa only [f, Fin.snoc_last, Fin.snoc_castSucc] using hn0 i
    · have hj : j = Fin.last m := le_antisymm j.le_last hij
      subst j
      exact le_rfl
  let s : Resolution U (m + 1) :=
    { value := f
      basis := b
      decreasing := hf
      apply_basis := by
        intro i
        rw [hb]
        obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
        · simpa [v, f] using he i
        · simp [v, f, hUz] }
  exact ⟨r, s, hr0, by simp [s, f], fun i => by simp [s, f]⟩

end Euclidean

/-! ### Quadratic forms and trace for real Hermitian matrices -/

section MatrixTools

private lemma quad_matrix {K : Type*} [Fintype K] [DecidableEq K] (A : Matrix K K ℝ) (x : EuclideanSpace ℝ K) :
    quad A.toEuclideanLin x = ∑ i, ∑ j, x i * A i j * x j := by
  simp [quad, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Matrix.mulVec, mul_sum, mul_assoc, mul_comm, mul_left_comm]

private lemma trace_matrix_resolution {K : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix K K ℝ) {n : ℕ} (r : Resolution A.toEuclideanLin n) :
    ∑ i, r.value i = A.trace := by
  rw [← resolution_trace r, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun K ℝ)]
  apply sum_congr rfl
  intro i _
  simp [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Matrix.diag_apply,
    Pi.single_apply]

private lemma matrix_resolution_pos {K : Type*} [Fintype K] [DecidableEq K] {A : Matrix K K ℝ} (hA : A.PosSemidef)
    {n : ℕ} (r : Resolution A.toEuclideanLin n) (i : Fin n) : 0 ≤ r.value i := by
  rw [← quad_basis r]
  simpa [quad, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct] using
    (show 0 ≤ (A *ᵥ ⇑(r.basis i)) ⬝ᵥ ⇑(r.basis i) by
      simpa only [dotProduct_comm, star_trivial] using hA.dotProduct_mulVec_nonneg ⇑(r.basis i))

private def matrixResolution {K : Type*} [Fintype K] [DecidableEq K] (A : Matrix K K ℝ) (hA : A.IsHermitian) :
    Resolution A.toEuclideanLin (Fintype.card K) :=
  Resolution.ofSymmetric (isSymmetric_toEuclideanLin_iff.mpr hA) finrank_euclideanSpace

private def sumCoordinates {K : Type*} [Fintype K] : EuclideanSpace ℝ K →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [sum_add_distrib]
  map_smul' a x := by simp [mul_sum]

private lemma coordinate_zero_of_basisSpan {K : Type*} [Fintype K] {s : Finset K} {x : EuclideanSpace ℝ K}
    (hx : x ∈ basisSpan (EuclideanSpace.basisFun K ℝ) s) {i : K} (hi : i ∉ s) : x i = 0 := by
  classical
  have h := basisSpan_inner_zero (EuclideanSpace.basisFun K ℝ) hx hi
  simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    PiLp.ofLp_single, Pi.single_apply] using h

private lemma finrank_kernel_restrict {K : Type*} [Fintype K] (S : Submodule ℝ (EuclideanSpace ℝ K)) :
    Module.finrank ℝ S - 1 ≤
      Module.finrank ℝ (S ⊓ LinearMap.ker sumCoordinates : Submodule ℝ (EuclideanSpace ℝ K)) := by
  let f := (sumCoordinates (K := K)).comp S.subtype
  have hdim := f.finrank_range_add_finrank_ker
  have hle := f.range.finrank_le
  simp only [Module.finrank_self] at hle
  have hr : (f.ker).map S.subtype = S ⊓ (sumCoordinates (K := K)).ker := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨x, hx⟩, hy, rfl⟩
  rw [← hr, Submodule.finrank_map_subtype_eq]
  omega

end MatrixTools

/-! ### The split-matrix bound at the clique size -/

section Iteration

private def rowDegree {I J : Type*} [Fintype J] (A : Matrix I J ℝ) (i : I) : ℝ := ∑ j, A i j

private def colDegree {I J : Type*} [Fintype I] (A : Matrix I J ℝ) (j : J) : ℝ := ∑ i, A i j

private def missing {I J : Type*} (A : Matrix I J ℝ) : Matrix I J ℝ := fun i j => 1 - A i j

private def riccati {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (ε : ℝ) (W : Matrix J I ℝ) : Matrix J I ℝ :=
  fun j i => (A i j + colDegree A j * W j i + (W * missing A * W) j i) /
    (Fintype.card I + rowDegree A i + ε)

private def subStochastic {I J : Type*} [Fintype J] (W : Matrix J I ℝ) : Prop :=
  (∀ j i, 0 ≤ W j i) ∧ (∀ i, ∑ j, W j i ≤ 1)

private lemma riccati_nonneg {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℝ) (hA0 : ∀ i j, 0 ≤ A i j)
    (hA1 : ∀ i j, A i j ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    {W : Matrix J I ℝ} (hW : ∀ j i, 0 ≤ W j i) :
    ∀ j i, 0 ≤ riccati A ε W j i := by
  intro j i
  unfold riccati colDegree rowDegree missing
  apply div_nonneg
  · apply add_nonneg (add_nonneg (hA0 _ _) (mul_nonneg (sum_nonneg fun i _ => hA0 _ _) (hW _ _)))
    simp only [Matrix.mul_apply]
    exact sum_nonneg fun l _ => mul_nonneg
      (sum_nonneg fun m _ => mul_nonneg (hW _ _) (sub_nonneg.mpr (hA1 _ _))) (hW _ _)
  · exact add_nonneg (add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun j _ => hA0 _ _)) hε

private lemma riccati_mono {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℝ) (hA0 : ∀ i j, 0 ≤ A i j)
    (hA1 : ∀ i j, A i j ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) {W Z : Matrix J I ℝ}
    (hW : ∀ j i, 0 ≤ W j i) (hZ : ∀ j i, 0 ≤ Z j i)
    (h : ∀ j i, W j i ≤ Z j i) : ∀ j i, riccati A ε W j i ≤ riccati A ε Z j i := by
  intro j i
  unfold riccati
  apply div_le_div_of_nonneg_right _ (add_nonneg
    (add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun l _ => hA0 _ _)) hε)
  apply add_le_add
  · exact add_le_add_right (mul_le_mul_of_nonneg_left (h _ _) (sum_nonneg fun l _ => hA0 _ _)) _
  · simp only [Matrix.mul_apply]
    apply sum_le_sum
    intro l _
    apply mul_le_mul
    · exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (h _ _) (sub_nonneg.mpr (hA1 _ _))
    · exact h _ _
    · exact hW _ _
    · exact sum_nonneg fun m _ => mul_nonneg (hZ _ _) (sub_nonneg.mpr (hA1 _ _))

private lemma colDegree_missing {I J : Type*} [Fintype I] (A : Matrix I J ℝ) (j : J) :
    ∑ i, missing A i j = Fintype.card I - colDegree A j := by
  simp [missing, colDegree, sum_sub_distrib]

private lemma sum_riccati_le {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℝ) (hA0 : ∀ i j, 0 ≤ A i j)
    (hA1 : ∀ i j, A i j ≤ 1) (hI : 0 < Fintype.card I)
    {ε : ℝ} (hε : 0 ≤ ε) {W : Matrix J I ℝ} (hW : subStochastic W) (i : I) :
    ∑ j, riccati A ε W j i ≤ 1 := by
  have hden : 0 < (Fintype.card I : ℝ) + rowDegree A i + ε :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hI)
      (sum_nonneg fun j _ => hA0 _ _)) hε
  have hprod : ∑ j, (W * missing A * W) j i ≤
      ∑ j, (Fintype.card I - colDegree A j) * W j i := by
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    calc
      _ = ∑ l, (∑ m, (∑ j, W j m) * missing A m l) * W l i := by
        simp only [sum_mul]
        apply sum_congr rfl
        intro l _
        rw [sum_comm]
      _ ≤ ∑ l, (∑ m, missing A m l) * W l i := by
        apply sum_le_sum
        intro l _
        apply mul_le_mul_of_nonneg_right _ (hW.1 _ _)
        exact sum_le_sum fun m _ => mul_le_of_le_one_left (sub_nonneg.mpr (hA1 _ _)) (hW.2 m)
      _ = _ := by simp only [colDegree_missing]
  simp only [riccati, ← sum_div, sum_add_distrib]
  rw [div_le_one hden]
  have ht : ∑ j, colDegree A j * W j i +
      ∑ j, (Fintype.card I - colDegree A j) * W j i = (Fintype.card I : ℝ) * ∑ j, W j i := by
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have hcap := mul_le_mul_of_nonneg_left (hW.2 i) (Nat.cast_nonneg (Fintype.card I) : (0 : ℝ) ≤ _)
  dsimp only [rowDegree] at *
  linarith

private lemma exists_riccati {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℝ) (hA0 : ∀ i j, 0 ≤ A i j)
    (hA1 : ∀ i j, A i j ≤ 1) (hI : 0 < Fintype.card I) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ W : Matrix J I ℝ, subStochastic W ∧ riccati A ε W = W := by
  let u : ℕ → Matrix J I ℝ := fun t => (riccati A ε)^[t] 0
  have us (t : ℕ) : u (t + 1) = riccati A ε (u t) := Function.iterate_succ_apply' _ _ _
  have hu (t : ℕ) : subStochastic (u t) := by
    induction t with
    | zero => simp [u, subStochastic]
    | succ t ht =>
      rw [us]
      exact ⟨riccati_nonneg A hA0 hA1 hε ht.1, sum_riccati_le A hA0 hA1 hI hε ht⟩
  have hstep (t : ℕ) : ∀ j i, u t j i ≤ u (t + 1) j i := by
    induction t with
    | zero => exact (hu 1).1
    | succ t ht =>
      have hh := riccati_mono A hA0 hA1 hε (hu t).1 (hu (t + 1)).1 ht
      simpa only [← us] using hh
  have hm (j : J) (i : I) : Monotone (fun t => u t j i) :=
    monotone_nat_of_le_succ (fun t => hstep t j i)
  have hbound (t : ℕ) (j : J) (i : I) : u t j i ≤ 1 :=
    (single_le_sum (fun j _ => (hu t).1 j i) (mem_univ j)).trans ((hu t).2 i)
  have hb (j : J) (i : I) : BddAbove (Set.range fun t => u t j i) :=
    ⟨1, fun x ⟨t, ht⟩ => ht ▸ hbound t j i⟩
  let W : Matrix J I ℝ := fun j i => ⨆ t, u t j i
  have ht : Filter.Tendsto u Filter.atTop (nhds W) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i => tendsto_atTop_ciSup (hm j i) (hb j i)
  have hw : subStochastic W := by
    constructor
    · intro j i
      exact le_trans ((hu 0).1 j i) (le_ciSup (hb j i) 0)
    · intro i
      apply le_of_tendsto (tendsto_finsetSum univ (fun j _ =>
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht j) i)))
      exact Filter.Eventually.of_forall (fun t => (hu t).2 i)
  have hc : Continuous (riccati A ε) := by
    unfold riccati
    fun_prop
  have ht' : Filter.Tendsto (fun t => u (t + 1)) Filter.atTop (nhds W) :=
    ht.comp (Filter.tendsto_add_atTop_nat 1)
  refine ⟨W, hw, ?_⟩
  exact tendsto_nhds_unique (hc.continuousAt.tendsto.comp ht)
    (by simpa only [Function.comp_def, ← us] using ht')

private lemma riccati_equation {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℝ) (hA0 : ∀ i j, 0 ≤ A i j)
    (hI : 0 < Fintype.card I) {W : Matrix J I ℝ} (hW : riccati A 0 W = W) :
    W * diagonal (fun i => Fintype.card I + rowDegree A i) =
      Aᵀ + diagonal (colDegree A) * W + W * missing A * W := by
  ext j i
  have hd : (Fintype.card I : ℝ) + rowDegree A i ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hI)
      (sum_nonneg fun j _ => hA0 _ _))
  have h := congrFun (congrFun hW j) i
  simp only [riccati, add_zero] at h
  simpa [mul_diagonal, diagonal_mul] using (div_eq_iff hd).mp h |>.symm

/-! #### Variational estimates for split matrices -/

private def splitMatrix {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℝ) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  fromBlocks (diagonal (fun i => Fintype.card I + rowDegree A i) - of 1)
    (-A) (-Aᵀ) (diagonal (colDegree A))

private def upperBlock {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (A : Matrix I J ℝ) (W : Matrix J I ℝ) : Matrix I I ℝ :=
  diagonal (fun i => Fintype.card I + rowDegree A i) - missing A * W

private def smallBlock {I J : Type*} [Fintype I] [DecidableEq J]
    (A : Matrix I J ℝ) (W : Matrix J I ℝ) : Matrix J J ℝ :=
  diagonal (colDegree A) + W * missing A

private lemma splitMatrix_isHermitian {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℝ) : (splitMatrix A).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · by_cases h : i = j
    · simp [splitMatrix, h]
    · simp [splitMatrix, h, Ne.symm h]
  · simp [splitMatrix]
  · simp [splitMatrix]
  · by_cases h : i = j
    · simp [splitMatrix, h]
    · simp [splitMatrix, h, Ne.symm h]

private lemma smallBlock_no_large_eigenvalue {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (A : Matrix I J ℝ)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    {W : Matrix J I ℝ} (hW : subStochastic W)
    {μ : ℝ} (hμ : Fintype.card I < μ) {v : J → ℝ}
    (hv : smallBlock A W *ᵥ v = μ • v) : v = 0 := by
  let Y := smallBlock A W
  have hyv : Y *ᵥ v = μ • v := hv
  have hy0 (j l : J) : 0 ≤ Y j l := by
    apply add_nonneg
    · by_cases h : j = l <;> simp [h, colDegree,
        sum_nonneg (fun i _ => hA0 i l)]
    · exact sum_nonneg fun i _ => mul_nonneg (hW.1 _ _) (sub_nonneg.mpr (hA1 _ _))
  have hycol (l : J) : ∑ j, Y j l ≤ Fintype.card I := by
    simp only [Y, smallBlock, Matrix.add_apply, sum_add_distrib, Matrix.mul_apply]
    simp only [diagonal_apply, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [sum_comm]
    simp only [← sum_mul]
    calc
      _ ≤ colDegree A l + ∑ i, missing A i l := by
        apply add_le_add_right
        exact sum_le_sum fun i _ => mul_le_of_le_one_left
          (sub_nonneg.mpr (hA1 _ _)) (hW.2 i)
      _ = _ := by rw [colDegree_missing]; ring
  have hbound : μ * ∑ j, |v j| ≤ (Fintype.card I : ℝ) * ∑ j, |v j| := by
    calc
      _ = ∑ j, |(Y *ᵥ v) j| := by
        rw [hyv, mul_sum]
        simp [abs_mul, abs_of_nonneg (le_trans (Nat.cast_nonneg _) hμ.le)]
      _ ≤ ∑ j, ∑ l, Y j l * |v l| := by
        apply sum_le_sum
        intro j _
        simpa [mulVec, dotProduct, abs_mul, abs_of_nonneg (hy0 j _)] using
          abs_sum_le_sum_abs (fun l => Y j l * v l) univ
      _ ≤ _ := by
        rw [sum_comm]
        simp only [← sum_mul, mul_sum]
        exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hycol l) (abs_nonneg _)
  have hsum0 : ∑ j, |v j| = 0 := by
    have hh : 0 ≤ ∑ j, |v j| := sum_nonneg fun j _ => abs_nonneg _
    nlinarith
  ext j
  exact abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg _)).mp hsum0 j (mem_univ j))

private lemma splitMatrix_colsum {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℝ) (i : I ⊕ J) :
    ∑ j, splitMatrix A j i = 0 := by
  cases i with
  | inl i =>
    simp [splitMatrix, Fintype.sum_sum_type, diagonal_apply, sum_sub_distrib,
      rowDegree, sum_neg_distrib]
  | inr j =>
    simp [splitMatrix, Fintype.sum_sum_type, diagonal_apply, colDegree, sum_neg_distrib]

private lemma split_quad {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℝ) (v : EuclideanSpace ℝ (I ⊕ J)) :
    quad (splitMatrix A).toEuclideanLin v =
      (Fintype.card I : ℝ) * (∑ i, v (Sum.inl i)^2) - (∑ i, v (Sum.inl i))^2 +
        ∑ i, ∑ j, A i j * (v (Sum.inl i) - v (Sum.inr j))^2 := by
  rw [quad_matrix]
  simp only [Fintype.sum_sum_type, splitMatrix, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.neg_apply,
    transpose_apply, of_apply, Pi.one_apply, mul_sub, mul_neg, sub_mul, neg_mul,
    mul_one, sum_add_distrib, sum_sub_distrib, sum_neg_distrib]
  simp only [diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  simp only [rowDegree, colDegree, mul_add, add_mul, sum_add_distrib, mul_sum, sum_mul]
  have hcross : (∑ j, ∑ i, v (Sum.inr j) * A i j * v (Sum.inl i)) =
      ∑ i, ∑ j, A i j * v (Sum.inl i) * v (Sum.inr j) := by
    rw [sum_comm]
    congr 1
    funext i
    congr 1
    funext j
    ring
  have hdiag : (∑ j, ∑ i, v (Sum.inr j) * A i j * v (Sum.inr j)) =
      ∑ i, ∑ j, A i j * v (Sum.inr j)^2 := by
    rw [sum_comm]
    congr 1
    funext i
    congr 1
    funext j
    ring
  rw [hcross, hdiag]
  simp only [← sum_mul, ← mul_sum]
  have hterm : ∑ i, ∑ j, A i j * (v (Sum.inl i) - v (Sum.inr j))^2 =
      (∑ i, ∑ j, A i j * v (Sum.inl i)^2) -
        2 * (∑ i, ∑ j, A i j * v (Sum.inl i) * v (Sum.inr j)) +
          ∑ i, ∑ j, A i j * v (Sum.inr j)^2 := by
    simp only [← sum_sub_distrib, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [hterm]
  simp only [pow_two, mul_sum, sum_mul]
  simp only [mul_assoc, mul_comm, mul_left_comm]
  simp only [← sum_mul, ← mul_sum]
  ring_nf
  simp only [← sum_mul]
  ring

private lemma split_quad_lower {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℝ) (hA0 : ∀ i j, 0 ≤ A i j)
    (v : EuclideanSpace ℝ (I ⊕ J)) :
    (Fintype.card I : ℝ) * (∑ i, v (Sum.inl i)^2) - (∑ i, v (Sum.inl i))^2 ≤
      quad (splitMatrix A).toEuclideanLin v := by
  rw [split_quad]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (hA0 _ _) (sq_nonneg _))

private lemma split_quad_on_independent {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℝ) (v : EuclideanSpace ℝ (I ⊕ J))
    (hv : ∀ i, v (Sum.inl i) = 0) :
    quad (splitMatrix A).toEuclideanLin v = ∑ j, colDegree A j * v (Sum.inr j)^2 := by
  rw [split_quad]
  simp only [hv, zero_pow (by omega : 2 ≠ 0), sum_const_zero, mul_zero, sub_zero,
    zero_sub, neg_sq, zero_add]
  rw [sum_comm]
  simp only [colDegree, sum_mul]

private lemma split_quad_on_clique {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℝ) (v : EuclideanSpace ℝ (I ⊕ J))
    (hv : ∀ j, v (Sum.inr j) = 0) (hz : ∑ i, v (Sum.inl i) = 0)
    (hA0 : ∀ i j, 0 ≤ A i j) :
    (Fintype.card I : ℝ) * ‖v‖ ^ 2 ≤ quad (splitMatrix A).toEuclideanLin v := by
  have hh := split_quad_lower A hA0 v
  simpa [hz, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, hv] using hh

private lemma split_value_lower {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℝ) (hA0 : ∀ i j, 0 ≤ A i j)
    {n : ℕ} (hn : Fintype.card (I ⊕ J) = n) (r : Resolution (splitMatrix A).toEuclideanLin n)
    (i : Fin n) (hi : i.val + 1 < Fintype.card I) : Fintype.card I ≤ r.value i := by
  let C : Finset (I ⊕ J) := univ.filter (fun v => ∃ a : I, v = Sum.inl a)
  let S := basisSpan (EuclideanSpace.basisFun (I ⊕ J) ℝ) C
  have hc : C.card = Fintype.card I := by
    have hh : C = univ.map Function.Embedding.inl := by ext v; cases v <;> simp [C]
    rw [hh, card_map, card_univ]
  apply value_ge_of_subspace r (finrank_euclideanSpace.trans hn)
    (S ⊓ LinearMap.ker sumCoordinates) i
  · have hd := finrank_kernel_restrict S
    have hs : Module.finrank ℝ S = Fintype.card I := by dsimp [S]; rw [finrank_basisSpan, hc]
    rw [hs] at hd
    omega
  · intro x hx
    have hxR : ∀ j, x (Sum.inr j) = 0 := fun j => coordinate_zero_of_basisSpan hx.1 (by simp [C])
    have hz : ∑ j, x (Sum.inl j) = 0 := by
      have hh := hx.2
      simpa [LinearMap.mem_ker, sumCoordinates, Fintype.sum_sum_type, hxR] using hh
    exact split_quad_on_clique A x hxR hz hA0

private lemma split_value_upper {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℝ) {δ : ℝ} (hδ : ∀ j, colDegree A j ≤ δ)
    {n : ℕ} (hn : Fintype.card (I ⊕ J) = n) (r : Resolution (splitMatrix A).toEuclideanLin n)
    (i : Fin n) (hi : Fintype.card I ≤ i.val) : r.value i ≤ δ := by
  let C : Finset (I ⊕ J) := univ.filter (fun v => ∃ b : J, v = Sum.inr b)
  let S := basisSpan (EuclideanSpace.basisFun (I ⊕ J) ℝ) C
  have hc : C.card = Fintype.card J := by
    have hh : C = univ.map Function.Embedding.inr := by ext v; cases v <;> simp [C]
    rw [hh, card_map, card_univ]
  apply value_le_of_subspace r (finrank_euclideanSpace.trans hn) S i
  · dsimp [S]
    rw [finrank_basisSpan, hc]
    have hh := hn
    rw [Fintype.card_sum] at hh
    omega
  · intro x hx
    have hxL : ∀ j, x (Sum.inl j) = 0 := fun j => coordinate_zero_of_basisSpan hx (by simp [C])
    rw [split_quad_on_independent A x hxL, EuclideanSpace.real_norm_sq_eq,
      Fintype.sum_sum_type]
    simp only [hxL, zero_pow (by omega : 2 ≠ 0), sum_const_zero, zero_add, mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hδ j) (sq_nonneg _)

private lemma split_uniform_quad {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (x : EuclideanSpace ℝ (I ⊕ J)) (hx : ∑ v, x v = 0) :
    quad (splitMatrix (of 1 : Matrix I J ℝ)).toEuclideanLin x =
      (Fintype.card I : ℝ) * ‖x‖ ^ 2 + (Fintype.card J : ℝ) * ∑ i, x (Sum.inl i)^2 +
        (∑ i, x (Sum.inl i))^2 := by
  rw [split_quad]
  have hz : ∑ j, x (Sum.inr j) = - ∑ i, x (Sum.inl i) := by
    rw [Fintype.sum_sum_type] at hx
    linarith
  have he : ∑ i, ∑ j, (of 1 : Matrix I J ℝ) i j * (x (Sum.inl i) - x (Sum.inr j))^2 =
      (Fintype.card J : ℝ) * ∑ i, x (Sum.inl i)^2 +
        2 * (∑ i, x (Sum.inl i))^2 + (Fintype.card I : ℝ) * ∑ j, x (Sum.inr j)^2 := by
    simp only [of_apply, Pi.one_apply, one_mul]
    simp only [sub_sq, sum_sub_distrib, sum_add_distrib, mul_sum, sum_const,
      nsmul_eq_mul, card_univ]
    simp only [← mul_sum, ← sum_mul, hz]
    ring
  rw [he, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  ring

private lemma sum_zero_of_eigenvector {K : Type*} [Fintype K] (L : Matrix K K ℝ)
    (hL : ∀ j, ∑ i, L i j = 0) {μ : ℝ} (hμ : μ ≠ 0) {v : K → ℝ}
    (hv : L *ᵥ v = μ • v) : ∑ i, v i = 0 := by
  have h := congrArg (fun x : K → ℝ => ∑ i, x i) hv
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← mul_sum] at h
  rw [sum_comm] at h
  simp only [← sum_mul, hL, zero_mul, sum_const_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hμ

private lemma split_eigenvector_equations {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℝ) {μ : ℝ} (hμ : μ ≠ 0)
    {v : I ⊕ J → ℝ} (hv : splitMatrix A *ᵥ v = μ • v) :
    diagonal (fun i => Fintype.card I + rowDegree A i) *ᵥ (v ∘ Sum.inl) +
      missing A *ᵥ (v ∘ Sum.inr) = μ • (v ∘ Sum.inl) ∧
    diagonal (colDegree A) *ᵥ (v ∘ Sum.inr) - Aᵀ *ᵥ (v ∘ Sum.inl) = μ • (v ∘ Sum.inr) := by
  have hz := sum_zero_of_eigenvector (splitMatrix A) (splitMatrix_colsum A) hμ hv
  rw [Fintype.sum_sum_type] at hz
  constructor
  · ext i
    have hi := congrFun hv (Sum.inl i)
    simp only [splitMatrix, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, Matrix.sub_apply, Matrix.neg_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, sum_sub_distrib, of_apply, Pi.one_apply, one_mul, neg_mul, sum_neg_distrib] at hi
    simp only [Pi.add_apply, mulVec, dotProduct, missing, Function.comp_def,
      sub_mul, one_mul, sum_sub_distrib, Pi.smul_apply, smul_eq_mul]
    linarith
  · ext j
    have hj := congrFun hv (Sum.inr j)
    simpa [splitMatrix, mulVec, dotProduct, Fintype.sum_sum_type, sum_neg_distrib,
      Function.comp_def, sub_eq_add_neg, add_comm] using hj

private lemma large_eigenvector_graph {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℝ)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    {W : Matrix J I ℝ} (hW : subStochastic W)
    (heq : W * diagonal (fun i => Fintype.card I + rowDegree A i) =
      Aᵀ + diagonal (colDegree A) * W + W * missing A * W)
    {μ : ℝ} (hμ : Fintype.card I < μ) {v : I ⊕ J → ℝ}
    (hv : splitMatrix A *ᵥ v = μ • v) :
    v ∘ Sum.inr = -(W *ᵥ (v ∘ Sum.inl)) ∧
      upperBlock A W *ᵥ (v ∘ Sum.inl) = μ • (v ∘ Sum.inl) := by
  let x := v ∘ Sum.inl
  let y := v ∘ Sum.inr
  have hab := split_eigenvector_equations A
    (ne_of_gt (lt_of_le_of_lt (Nat.cast_nonneg _) hμ)) hv
  change diagonal (fun i => Fintype.card I + rowDegree A i) *ᵥ x + missing A *ᵥ y = μ • x ∧
    diagonal (colDegree A) *ᵥ y - Aᵀ *ᵥ x = μ • y at hab
  have hid : smallBlock A W * W = W * diagonal (fun i => Fintype.card I + rowDegree A i) - Aᵀ := by
    rw [smallBlock, Matrix.add_mul, heq]
    module
  have hY : smallBlock A W *ᵥ (y + W *ᵥ x) = μ • (y + W *ᵥ x) := by
    rw [mulVec_add, mulVec_mulVec, hid, sub_mulVec]
    have htop := congrArg (fun z : I → ℝ => W *ᵥ z) hab.1
    simp only [mulVec_add, mulVec_mulVec, mulVec_smul] at htop
    simp only [smallBlock, add_mulVec]
    rw [smul_add]
    have hbot := hab.2
    calc
      _ = (diagonal (colDegree A) *ᵥ y - Aᵀ *ᵥ x) +
        ((W * diagonal (fun i => Fintype.card I + rowDegree A i)) *ᵥ x +
          (W * missing A) *ᵥ y) := by module
      _ = _ := by rw [hbot, htop]
  have hz := smallBlock_no_large_eigenvalue A hA0 hA1 hW hμ hY
  have hy : y = -(W *ᵥ x) := eq_neg_of_add_eq_zero_left hz
  refine ⟨hy, ?_⟩
  rw [upperBlock, sub_mulVec, ← mulVec_mulVec]
  simpa [hy, mulVec_neg, sub_eq_add_neg] using hab.1

private lemma trace_of_independent_eigenvectors {K : Type*} [Fintype K]
    (X U : Matrix K K ℝ) (μ : K → ℝ) (hU : LinearIndependent ℝ U.col)
    (hμ : ∀ j, X *ᵥ U.col j = μ j • U.col j) : X.trace = ∑ i, μ i := by
  classical
  have hu : IsUnit U := mulVec_injective_iff_isUnit.mp
    (mulVec_injective_iff.mpr hU)
  have hd : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hu
  have hmat : X * U = U * diagonal μ := by
    ext i j
    rw [mul_diagonal]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using
      congrFun (hμ j) i
  have hm : U⁻¹ * (X * U) = diagonal μ := by
    rw [hmat, ← Matrix.mul_assoc, nonsing_inv_mul U hd, Matrix.one_mul]
  calc
    X.trace = (U⁻¹ * (X * U)).trace := by
      rw [trace_mul_comm, Matrix.mul_assoc, mul_nonsing_inv U hd, Matrix.mul_one]
    _ = _ := by rw [hm, trace_diagonal]

private lemma sum_first_reindex {I : Type*} [Fintype I] {n : ℕ} (f : Fin n → ℝ) (hk : Fintype.card I ≤ n) :
    firstSum f (Fintype.card I) =
      ∑ i : I, f (Fin.castLE hk (Fintype.equivFin I i)) := by
  calc
    firstSum f (Fintype.card I) = ∑ i : Fin (Fintype.card I), f (Fin.castLE hk i) := by
      apply sum_bij (fun i hi => (⟨i.val, (mem_filter.mp hi).2⟩ : Fin (Fintype.card I)))
      · simp
      · intro i hi j hj hij
        exact Fin.ext (congrArg (fun z : Fin (Fintype.card I) => z.val) hij)
      · intro j _
        exact ⟨Fin.castLE hk j, by simp, rfl⟩
      · intro i hi
        rfl
    _ = _ := (Fintype.sum_equiv (Fintype.equivFin I) _ _ (fun _ => rfl)).symm

private lemma split_strict_sum {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℝ)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (hI : 0 < Fintype.card I) {n : ℕ} (hn : Fintype.card (I ⊕ J) = n)
    (r : Resolution (splitMatrix A).toEuclideanLin n)
    (hgap : ∀ i : Fin n, i.val < Fintype.card I → Fintype.card I < r.value i) :
    firstSum r.value (Fintype.card I) ≤ (Fintype.card I : ℝ)^2 + ∑ i, rowDegree A i := by
  have hk : Fintype.card I ≤ n := by rw [← hn, Fintype.card_sum]; omega
  obtain ⟨W, hW, hfix⟩ := exists_riccati A hA0 hA1 hI (le_refl (0 : ℝ))
  have heq := riccati_equation A hA0 hI hfix
  let e : I → Fin n := fun i => Fin.castLE hk (Fintype.equivFin I i)
  let U : Matrix I I ℝ := fun i j => r.basis (e j) (Sum.inl i)
  have he : Function.Injective e :=
    (Fin.castLE_injective hk).comp (Fintype.equivFin I).injective
  have hv (i : I) : splitMatrix A *ᵥ ⇑(r.basis (e i)) = r.value (e i) • ⇑(r.basis (e i)) := by
    have h := congrArg (fun x : EuclideanSpace ℝ (I ⊕ J) => ⇑x) (r.apply_basis (e i))
    simpa [Matrix.toLpLin_apply] using h
  have hh (i : I) := large_eigenvector_graph A hA0 hA1 hW heq
    (hgap (e i) (Fintype.equivFin I i).isLt) (hv i)
  have hli : LinearIndependent ℝ U.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hb : ∑ i, c i • r.basis (e i) = 0 := by
      apply PiLp.ext
      intro z
      cases z with
      | inl z =>
        have h := congrFun hc z
        change (∑ i, c i • U.col i) z = (0 : I → ℝ) z at h
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
        change ∑ i, c i * r.basis (e i) (Sum.inl z) = 0 at h
        simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, PiLp.zero_apply] using h
      | inr z =>
        have ht : ∑ i, c i • (⇑(r.basis (e i)) ∘ Sum.inr) = 0 := by
          simp_rw [(hh _).1]
          simp only [smul_neg, ← mulVec_smul, sum_neg_distrib, ← Matrix.mulVec_sum]
          have hx : ∑ i, c i • (⇑(r.basis (e i)) ∘ Sum.inl) = 0 := hc
          rw [hx, mulVec_zero, neg_zero]
        have h := congrFun ht z
        simpa using h
    have hbase : LinearIndependent ℝ (fun i : I => r.basis (e i)) := by
      simpa only [Function.comp_def, OrthonormalBasis.coe_toBasis] using
        r.basis.toBasis.linearIndependent.comp e he
    exact (Fintype.linearIndependent_iff.mp hbase) c hb
  have htr : (upperBlock A W).trace = ∑ i : I, r.value (e i) :=
    trace_of_independent_eigenvectors (upperBlock A W) U _ hli (fun i => (hh i).2)
  have hpos : 0 ≤ (missing A * W).trace := by
    apply sum_nonneg
    intro i _
    exact sum_nonneg fun j _ => mul_nonneg (sub_nonneg.mpr (hA1 _ _)) (hW.1 _ _)
  rw [sum_first_reindex r.value hk, ← htr]
  simp only [upperBlock, trace_sub, trace_diagonal, sum_add_distrib, sum_const,
    card_univ, nsmul_eq_mul]
  nlinarith

private lemma split_quad_mono {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B : Matrix I J ℝ} (h : ∀ i j, A i j ≤ B i j)
    (x : EuclideanSpace ℝ (I ⊕ J)) :
    quad (splitMatrix A).toEuclideanLin x ≤ quad (splitMatrix B).toEuclideanLin x := by
  rw [split_quad, split_quad]
  exact add_le_add_right (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (h i j) (sq_nonneg _)) _

private lemma split_quad_mix {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℝ) (t : ℝ) (x : EuclideanSpace ℝ (I ⊕ J)) :
    quad (splitMatrix (fun i j => (1 - t) * A i j + t)).toEuclideanLin x =
      (1 - t) * quad (splitMatrix A).toEuclideanLin x +
        t * quad (splitMatrix (of 1 : Matrix I J ℝ)).toEuclideanLin x := by
  rw [split_quad (fun i j => (1 - t) * A i j + t) x, split_quad A x,
    split_quad (of 1 : Matrix I J ℝ) x]
  simp only [of_apply, Pi.one_apply, one_mul, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  ring

private lemma split_weak_sum {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (A : Matrix I J ℝ)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (hI : 0 < Fintype.card I) (hJ : 0 < Fintype.card J)
    {δ : ℝ} (hδ : ∀ j, colDegree A j ≤ δ) (hδN : δ < Fintype.card I)
    {n : ℕ} (hn : Fintype.card (I ⊕ J) = n) (r : Resolution (splitMatrix A).toEuclideanLin n)
    (hgap : ∀ i : Fin n, i.val < Fintype.card I → Fintype.card I ≤ r.value i) :
    firstSum r.value (Fintype.card I) ≤ (Fintype.card I : ℝ)^2 + ∑ i, rowDegree A i := by
  have hk : Fintype.card I ≤ n := by rw [← hn, Fintype.card_sum]; omega
  have hn' : Module.finrank ℝ (EuclideanSpace ℝ (I ⊕ J)) = n := finrank_euclideanSpace.trans hn
  let S := basisSpan r.basis (univ.filter fun i : Fin n => i.val < Fintype.card I)
  have hdim : Module.finrank ℝ S = Fintype.card I := by
    dsimp [S]
    rw [finrank_basisSpan, Fin.card_filter_val_lt, min_eq_right hk]
  have hl (x : EuclideanSpace ℝ (I ⊕ J)) (hx : x ∈ S) :
      (Fintype.card I : ℝ) * ‖x‖ ^ 2 ≤ quad (splitMatrix A).toEuclideanLin x :=
    quad_ge_on_basisSpan r (fun i hi => hgap i (mem_filter.mp hi).2) hx
  have hs0 (x : EuclideanSpace ℝ (I ⊕ J)) (hx : x ∈ S) : ∑ v, x v = 0 := by
    apply Submodule.span_induction (p := fun x _ => sumCoordinates x = 0)
      (fun y hy => ?_) (by simp) (fun x y _ _ hx hy => by simp [map_add, hx, hy])
      (fun a x _ hx => by simp [map_smul, hx]) hx
    obtain ⟨i, hi, rfl⟩ := hy
    have hv : splitMatrix A *ᵥ ⇑(r.basis i) = r.value i • ⇑(r.basis i) := by
      simpa [Matrix.toLpLin_apply] using congrArg
        (fun x : EuclideanSpace ℝ (I ⊕ J) => ⇑x) (r.apply_basis i)
    exact sum_zero_of_eigenvector (splitMatrix A) (splitMatrix_colsum A)
      (ne_of_gt (lt_of_lt_of_le (Nat.cast_pos.mpr hI) (hgap i (mem_filter.mp hi).2))) hv
  have hu (x : EuclideanSpace ℝ (I ⊕ J)) (hx : x ∈ S) (hx0 : x ≠ 0) :
      (Fintype.card I : ℝ) * ‖x‖ ^ 2 < quad (splitMatrix (of 1 : Matrix I J ℝ)).toEuclideanLin x := by
    have hpos : 0 < ∑ i, x (Sum.inl i)^2 := by
      by_contra! hh
      have hz := le_antisymm hh (sum_nonneg fun i _ => sq_nonneg (x (Sum.inl i)))
      have hxL : ∀ i, x (Sum.inl i) = 0 := fun i => sq_eq_zero_iff.mp
        ((sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hz i (mem_univ i))
      have hlow := hl x hx
      have hupper : quad (splitMatrix A).toEuclideanLin x ≤ δ * ‖x‖^2 := by
        rw [split_quad_on_independent A x hxL, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
        simp only [hxL, zero_pow (by omega : 2 ≠ 0), sum_const_zero, zero_add, mul_sum]
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hδ j) (sq_nonneg _)
      have hnorm : 0 < ‖x‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx0)
      nlinarith
    rw [split_uniform_quad x (hs0 x hx)]
    have hJ' : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr hJ
    nlinarith [sq_nonneg (∑ i, x (Sum.inl i))]
  have hbound (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
      firstSum r.value (Fintype.card I) ≤ (Fintype.card I : ℝ)^2 +
        ∑ i, rowDegree (fun i j => (1 - t) * A i j + t) i := by
    let B : Matrix I J ℝ := fun i j => (1 - t) * A i j + t
    let q := Resolution.ofSymmetric (isSymmetric_toEuclideanLin_iff.mpr (splitMatrix_isHermitian B)) hn'
    have hB0 (i : I) (j : J) : 0 ≤ B i j :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hA0 i j)) ht.le
    have hB1 (i : I) (j : J) : B i j ≤ 1 := by
      dsimp [B]
      nlinarith [hA1 i j]
    have hg (i : Fin n) (hi : i.val < Fintype.card I) : Fintype.card I < q.value i := by
      apply value_pos_of_strict_subspace q hn' S i (by omega)
      intro x hx hx0
      have ha := hl x hx
      have hb := hu x hx hx0
      change _ < quad (splitMatrix B).toEuclideanLin x
      rw [split_quad_mix]
      nlinarith
    have hf : firstSum r.value (Fintype.card I) ≤ firstSum q.value (Fintype.card I) := by
      apply firstSum_le_of_quad_le r q _ hk
      apply split_quad_mono
      intro i j
      dsimp [B]
      nlinarith [hA1 i j]
    exact hf.trans (split_strict_sum B hB0 hB1 hI hn q hg)
  have heval : ∀ t : ℝ, (Fintype.card I : ℝ)^2 +
      ∑ i, rowDegree (fun i j => (1 - t) * A i j + t) i =
      (Fintype.card I : ℝ)^2 + ∑ i, rowDegree A i +
        t * ((Fintype.card I : ℝ) * Fintype.card J - ∑ i, rowDegree A i) := by
    intro t
    simp only [rowDegree, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    ring
  have hlim : Filter.Tendsto (fun t : ℝ => (Fintype.card I : ℝ)^2 + ∑ i, rowDegree A i +
      t * ((Fintype.card I : ℝ) * Fintype.card J - ∑ i, rowDegree A i)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((Fintype.card I : ℝ)^2 + ∑ i, rowDegree A i)) := by
    have hc : Continuous (fun t : ℝ => (Fintype.card I : ℝ)^2 + ∑ i, rowDegree A i +
      t * ((Fintype.card I : ℝ) * Fintype.card J - ∑ i, rowDegree A i)) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).continuousWithinAt.tendsto
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with t ht ht1
  rw [← heval]
  exact hbound t ht ht1.le

end Iteration

/-! ### Split graphs, complements, and induction on prefixes and edges -/

section GraphTools

private def graphResolution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Resolution (G.lapMatrix ℝ).toEuclideanLin (Fintype.card V) :=
  matrixResolution (G.lapMatrix ℝ) (G.isHermitian_lapMatrix ℝ)

private def degreeCap {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  ∑ v, (min (G.degree v) k : ℕ)

private lemma graph_trace {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).trace = ∑ v, (G.degree v : ℝ) := by
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.trace, Matrix.diag]

private lemma graph_quad {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : EuclideanSpace ℝ V) :
    quad (G.lapMatrix ℝ).toEuclideanLin x =
      (∑ i, ∑ j, if G.Adj i j then (x i - x j)^2 else 0) / 2 := by
  rw [← G.lapMatrix_toLinearMap₂' ℝ ⇑x]
  simp [quad, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.toLinearMap₂'_apply', dotProduct_comm]

private lemma graph_quad_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : EuclideanSpace ℝ V) :
    0 ≤ quad (G.lapMatrix ℝ).toEuclideanLin x := by
  rw [graph_quad]
  positivity

private lemma graph_quad_mono {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGH : G ≤ H) (x : EuclideanSpace ℝ V) :
    quad (G.lapMatrix ℝ).toEuclideanLin x ≤ quad (H.lapMatrix ℝ).toEuclideanLin x := by
  rw [graph_quad, graph_quad]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases h : G.Adj i j
  · simp [h, hGH h]
  · simp only [h, ↓reduceIte]
    split_ifs <;> positivity

private lemma degreeCap_all {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    degreeCap G (Fintype.card V) = ∑ v, (G.degree v : ℝ) := by
  apply sum_congr rfl
  intro v _
  rw [min_eq_left (G.degree_lt_card_verts v).le]

private lemma degreeCap_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : degreeCap G 0 = 0 := by
  simp [degreeCap]

private lemma degreeCap_step {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    degreeCap G (k + 1) = degreeCap G k + ((univ.filter fun v => k + 1 ≤ G.degree v).card : ℝ) := by
  simp only [degreeCap, ← sum_boole (p := fun v => k + 1 ≤ G.degree v), ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases h : k + 1 ≤ G.degree v
  · simp [h, min_eq_right (Nat.le_of_succ_le h)]
  · have hv : G.degree v ≤ k := by omega
    simp [h, min_eq_left hv, min_eq_left (Nat.le_succ_of_le hv)]

private lemma graph_compl_matrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Gᶜ.lapMatrix ℝ = (Fintype.card V : ℝ) • (1 : Matrix V V ℝ) - of 1 - G.lapMatrix ℝ := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    have hd := G.degree_lt_card_verts i
    have hn : 1 ≤ Fintype.card V := (Nat.zero_le (G.degree i)).trans_lt hd
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.degree_compl,
      Nat.cast_sub (Nat.le_sub_one_of_lt hd), Nat.cast_sub hn]
  · by_cases ha : G.Adj i j <;>
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h, ha,
        SimpleGraph.compl_adj]

private lemma graph_complement_values {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (hn : Fintype.card V = m + 1)
    (r : Resolution (G.lapMatrix ℝ).toEuclideanLin (m + 1))
    (s : Resolution (Gᶜ.lapMatrix ℝ).toEuclideanLin (m + 1)) :
    r.value (Fin.last m) = 0 ∧ s.value (Fin.last m) = 0 ∧
      ∀ i : Fin m, s.value i.castSucc = Fintype.card V - r.value i.rev.castSucc := by
  classical
  let z₀ : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have hz0 : z₀ ≠ 0 := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    intro h
    have hh := congrArg (fun x : EuclideanSpace ℝ V => x i) h
    simp [z₀] at hh
  let z : EuclideanSpace ℝ V := ‖z₀‖⁻¹ • z₀
  have hz : ‖z‖ = 1 := norm_smul_inv_norm hz0
  have ht : (G.lapMatrix ℝ).toEuclideanLin z = 0 := by
    rw [map_smul]
    have h := G.lapMatrix_mulVec_one_eq_zero ℝ
    have h' : (G.lapMatrix ℝ).toEuclideanLin z₀ = 0 := by
      apply PiLp.ext
      intro i
      simpa [Matrix.toLpLin_apply, z₀, Pi.one_def] using congrFun h i
    rw [h', smul_zero]
  have hu : (Gᶜ.lapMatrix ℝ).toEuclideanLin z = 0 := by
    rw [map_smul]
    have h := Gᶜ.lapMatrix_mulVec_one_eq_zero ℝ
    have h' : (Gᶜ.lapMatrix ℝ).toEuclideanLin z₀ = 0 := by
      apply PiLp.ext
      intro i
      simpa [Matrix.toLpLin_apply, z₀, Pi.one_def] using congrFun h i
    rw [h', smul_zero]
  have hc (x : EuclideanSpace ℝ V) (hx : inner ℝ z x = 0) :
      (Gᶜ.lapMatrix ℝ).toEuclideanLin x = (Fintype.card V : ℝ) • x - (G.lapMatrix ℝ).toEuclideanLin x := by
    have hs : ∑ i, x i = 0 := by
      have hnz : ‖z₀‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hz0)
      simp only [z, inner_smul_left, conj_trivial] at hx
      have hh := (mul_eq_zero.mp hx).resolve_left hnz
      simpa [z₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using hh
    have hJ : (of 1 : Matrix V V ℝ) *ᵥ ⇑x = 0 := by
      ext i
      simpa [mulVec, dotProduct] using hs
    apply PiLp.ext
    intro i
    simp [Matrix.toLpLin_apply, graph_compl_matrix, hJ]
  obtain ⟨r', s', hr0, hs0, he⟩ := complement_resolution
    (finrank_euclideanSpace.trans hn) (isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix ℝ))
    hz ht hu (graph_quad_nonneg G) (graph_quad_nonneg Gᶜ) (Fintype.card V) hc
  have er := resolution_ext r r' (finrank_euclideanSpace.trans hn)
  have es := resolution_ext s s' (finrank_euclideanSpace.trans hn)
  simpa only [er, es] using And.intro hr0 (And.intro hs0 he)

private lemma degreeCap_complement {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m k : ℕ} (hn : Fintype.card V = m + 1) (hk : k ≤ m) :
    degreeCap Gᶜ (m - k) = (m - k : ℕ) * Fintype.card V -
      (∑ v, (G.degree v : ℝ)) + degreeCap G k := by
  classical
  have hc : ∀ v, G.degree v ≤ m := fun v => by
    have h := G.degree_lt_card_verts v
    omega
  have hv (v : V) : ((min (Gᶜ.degree v) (m - k) : ℕ) : ℝ) =
      ((m - k : ℕ) : ℝ) - (G.degree v : ℝ) + ((min (G.degree v) k : ℕ) : ℝ) := by
    rw [SimpleGraph.degree_compl, hn, Nat.add_sub_cancel]
    by_cases h : G.degree v ≤ k
    · rw [min_eq_left h, min_eq_right (by omega)]
      ring
    · rw [min_eq_right (by omega : k ≤ G.degree v), min_eq_left (by omega)]
      rw [Nat.cast_sub (hc v), Nat.cast_sub hk]
      ring
  simp only [degreeCap, hv, sum_add_distrib, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul]
  ring

private lemma graph_complement_excess {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {m k : ℕ} (hn : Fintype.card V = m + 1) (hk : k ≤ m)
    (r : Resolution (G.lapMatrix ℝ).toEuclideanLin (m + 1))
    (s : Resolution (Gᶜ.lapMatrix ℝ).toEuclideanLin (m + 1)) :
    firstSum s.value (m - k) - degreeCap Gᶜ (m - k) = firstSum r.value k - degreeCap G k := by
  have hv := graph_complement_values G hn r s
  rw [firstSum_complement_identity hk hv.1 (Fintype.card V) hv.2.2,
    degreeCap_complement G hn hk, trace_matrix_resolution, graph_trace]
  ring

private lemma graph_value_le_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hn : Fintype.card V = n) (r : Resolution (G.lapMatrix ℝ).toEuclideanLin n)
    (i : Fin n) : r.value i ≤ Fintype.card V := by
  classical
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let s := Resolution.ofSymmetric (isSymmetric_toEuclideanLin_iff.mpr (Gᶜ.isHermitian_lapMatrix ℝ))
      (finrank_euclideanSpace.trans hn)
    have hh := graph_complement_values G hn r s
    obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · have hn0 := matrix_resolution_pos (Gᶜ.posSemidef_lapMatrix ℝ) s i.rev.castSucc
      rw [hh.2.2, Fin.rev_rev] at hn0
      linarith
    · rw [hh.1]
      positivity

private lemma graph_edge_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : H ≤ G) (k : ℕ) (hk : k ≤ Fintype.card V) :
    firstSum (graphResolution G).value k ≤ firstSum (graphResolution H).value k +
      (∑ v, (G.degree v : ℝ)) - ∑ v, (H.degree v : ℝ) := by
  have hh := firstSum_le_add_total_difference (graphResolution H) (graphResolution G)
    (graph_quad_mono h) hk
  simpa only [trace_matrix_resolution, graph_trace] using hh

private lemma matrix_reindex_resolution {V : Type*} [Fintype V] [DecidableEq V]
    {W : Type*} [Fintype W] [DecidableEq W]
    (e : W ≃ V) (A : Matrix V V ℝ) {n : ℕ} (r : Resolution A.toEuclideanLin n) :
    ∃ s : Resolution (A.submatrix e e).toEuclideanLin n, s.value = r.value := by
  let l := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm
  have he (x : EuclideanSpace ℝ V) : (A.submatrix e e).toEuclideanLin (l x) = l (A.toEuclideanLin x) := by
    apply PiLp.ext
    intro w
    change ∑ v, A (e w) (e v) * x (e v) = ∑ v, A (e w) v * x v
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  exact ⟨r.transport l he, rfl⟩

/-! #### Reduction to a clique and an independent set -/

private def IsSplit {V : Type*} (G : SimpleGraph V) (C : Finset V) : Prop :=
  (∀ v ∈ C, ∀ w ∈ C, v ≠ w → G.Adj v w) ∧
    (∀ v ∉ C, ∀ w ∉ C, ¬ G.Adj v w)

private def crossMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : Matrix C ↥(Cᶜ) ℝ :=
  fun v w => if G.Adj v w then 1 else 0

private def splitEquiv {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V) : C ⊕ ↥(Cᶜ) ≃ V :=
  (Equiv.sumCongr (Equiv.refl C)
    (Equiv.subtypeEquivRight (p := fun v => v ∈ Cᶜ) (q := fun v => v ∈ (C : Set V)ᶜ)
      (fun v => by simp))).trans (Equiv.Set.sumCompl (C : Set V))

private lemma splitEquiv_inl {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset V) (v : C) : splitEquiv C (Sum.inl v) = v := rfl

private lemma splitEquiv_inr {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset V) (v : ↥(Cᶜ)) : splitEquiv C (Sum.inr v) = v := rfl

private lemma split_degree_clique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hs : IsSplit G C) (v : C) : (G.degree v : ℝ) = C.card - 1 + rowDegree (crossMatrix G C) v := by
  rw [G.degree_eq_sum_if_adj]
  rw [← Fintype.sum_equiv (splitEquiv C) (fun z : C ⊕ ↥(Cᶜ) => if G.Adj v (splitEquiv C z) then (1 : ℝ) else 0)
    (fun z : V => if G.Adj v z then (1 : ℝ) else 0) (fun _ => rfl)]
  rw [Fintype.sum_sum_type]
  have hadj (w : C) : G.Adj v w ↔ w ≠ v := by
    constructor
    · intro h hw
      subst w
      exact G.irrefl h
    · intro h
      exact hs.1 v v.2 w w.2 (fun hvw => h (Subtype.ext hvw.symm))
  simp only [splitEquiv_inl, splitEquiv_inr, hadj]
  have hh : (∑ w : C, if w ≠ v then (1 : ℝ) else 0) = C.card - 1 := by
    have hc : 1 ≤ C.card := card_pos.mpr ⟨(v : V), v.2⟩
    simp [sum_ite, filter_ne', card_erase_of_mem, Nat.cast_sub hc]
  rw [hh]
  rfl

private lemma split_degree_independent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hs : IsSplit G C) (v : ↥(Cᶜ)) : (G.degree v : ℝ) = colDegree (crossMatrix G C) v := by
  rw [G.degree_eq_sum_if_adj]
  rw [← Fintype.sum_equiv (splitEquiv C) (fun z : C ⊕ ↥(Cᶜ) => if G.Adj v (splitEquiv C z) then (1 : ℝ) else 0)
    (fun z : V => if G.Adj v z then (1 : ℝ) else 0) (fun _ => rfl)]
  rw [Fintype.sum_sum_type]
  have hzero (w : ↥(Cᶜ)) : ¬ G.Adj v w := hs.2 v (mem_compl.mp v.2) w (mem_compl.mp w.2)
  simp only [splitEquiv_inl, splitEquiv_inr, hzero, ↓reduceIte, sum_const_zero, add_zero]
  apply sum_congr rfl
  intro i _
  simp only [crossMatrix, G.adj_comm]
  rfl

private lemma crossMatrix_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    ∀ i j, 0 ≤ crossMatrix G C i j := by intros; unfold crossMatrix; split_ifs <;> norm_num

private lemma crossMatrix_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    ∀ i j, crossMatrix G C i j ≤ 1 := by intros; unfold crossMatrix; split_ifs <;> norm_num

private lemma split_matrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hs : IsSplit G C) : (G.lapMatrix ℝ).submatrix (splitEquiv C) (splitEquiv C) = splitMatrix (crossMatrix G C) := by
  ext v w
  cases v with
  | inl v =>
    cases w with
    | inl w =>
      by_cases h : v = w
      · subst w
        simp [splitMatrix, splitEquiv_inl, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
          split_degree_clique G hs v]
        ring
      · have hne : (v : V) ≠ w := fun hh => h (Subtype.ext hh)
        have ha := hs.1 v v.2 w w.2 hne
        simp [splitMatrix, splitEquiv_inl, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
          h, hne, ha]
    | inr w =>
      have hne : (v : V) ≠ w := by intro he; exact mem_compl.mp w.2 (he ▸ v.2)
      simp [splitMatrix, splitEquiv_inl, splitEquiv_inr, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        hne, crossMatrix]
  | inr v =>
    cases w with
    | inl w =>
      have hne : (v : V) ≠ w := by intro he; exact mem_compl.mp v.2 (he ▸ w.2)
      simp [splitMatrix, splitEquiv_inl, splitEquiv_inr, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        hne, crossMatrix, G.adj_comm]
    | inr w =>
      by_cases h : v = w
      · subst w
        simp [splitMatrix, splitEquiv_inr, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
          split_degree_independent G hs v]
      · have hne : (v : V) ≠ w := fun hh => h (Subtype.ext hh)
        have ha := hs.2 v (mem_compl.mp v.2) w (mem_compl.mp w.2)
        simp [splitMatrix, splitEquiv_inr, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
          h, hne, ha]

private lemma split_resolution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hs : IsSplit G C) {n : ℕ} (r : Resolution (G.lapMatrix ℝ).toEuclideanLin n) :
    ∃ s : Resolution (splitMatrix (crossMatrix G C)).toEuclideanLin n, s.value = r.value := by
  have h := matrix_reindex_resolution (splitEquiv C) (G.lapMatrix ℝ) r
  have heq := split_matrix_eq G hs
  rw [heq] at h
  exact h

private lemma split_lower {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hs : IsSplit G C) {n : ℕ} (hn : Fintype.card V = n)
    (r : Resolution (G.lapMatrix ℝ).toEuclideanLin n) (i : Fin n)
    (hi : i.val + 1 < C.card) : (C.card : ℝ) ≤ r.value i := by
  obtain ⟨s, he⟩ := split_resolution G hs r
  have hh := split_value_lower (crossMatrix G C) (crossMatrix_nonneg G C)
    ((Fintype.card_congr (splitEquiv C)).trans hn) s i (by simpa using hi)
  simpa [he] using hh

private lemma split_upper {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hs : IsSplit G C) {n : ℕ} (hn : Fintype.card V = n)
    (r : Resolution (G.lapMatrix ℝ).toEuclideanLin n) (i : Fin n) {δ : ℝ}
    (hδ : ∀ v ∉ C, (G.degree v : ℝ) ≤ δ) (hi : C.card ≤ i.val) : r.value i ≤ δ := by
  obtain ⟨s, he⟩ := split_resolution G hs r
  have hc (v : ↥(Cᶜ)) : colDegree (crossMatrix G C) v ≤ δ := by
    rw [← split_degree_independent G hs v]
    exact hδ v (mem_compl.mp v.2)
  have hh := split_value_upper (crossMatrix G C) hc
    ((Fintype.card_congr (splitEquiv C)).trans hn) s i (by simpa using hi)
  simpa [he] using hh

private lemma split_degree_upper {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hs : IsSplit G C) {v : V} (hv : v ∉ C) : G.degree v ≤ C.card := by
  classical
  have hh := split_degree_independent G hs (⟨v, mem_compl.mpr hv⟩ : ↥(Cᶜ))
  have hb : colDegree (crossMatrix G C) ⟨v, mem_compl.mpr hv⟩ ≤ C.card := by
    simpa [colDegree] using sum_le_sum
      (fun i (_ : i ∈ univ) => crossMatrix_le_one G C i ⟨v, mem_compl.mpr hv⟩)
  exact_mod_cast hh ▸ hb

private lemma split_degree_lower {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hs : IsSplit G C) {v : V} (hv : v ∈ C) : C.card - 1 ≤ G.degree v := by
  classical
  have hh := split_degree_clique G hs ⟨v, hv⟩
  have hpos : 0 ≤ rowDegree (crossMatrix G C) ⟨v, hv⟩ := sum_nonneg fun j _ => crossMatrix_nonneg G C _ _
  have hc : 1 ≤ C.card := card_pos.mpr ⟨v, hv⟩
  have hc' : ((C.card - 1 : ℕ) : ℝ) = C.card - 1 := by rw [Nat.cast_sub hc]; simp
  exact_mod_cast (show ((C.card - 1 : ℕ) : ℝ) ≤ G.degree v by rw [hc']; linarith)

private lemma split_complement {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {C : Finset V} (hs : IsSplit G C) : IsSplit Gᶜ Cᶜ := by
  constructor
  · intro v hv w hw hvw
    exact ⟨hvw, hs.2 v (mem_compl.mp hv) w (mem_compl.mp hw)⟩
  · intro v hv w hw ha
    have hv' : v ∈ C := by simpa using hv
    have hw' : w ∈ C := by simpa using hw
    exact ha.2 (hs.1 v hv' w hw' ha.1)

private lemma split_move_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hs : IsSplit G C) {v : V} (hv : v ∈ C) (hd : G.degree v < C.card) :
    IsSplit G (C.erase v) := by
  have hneigh : G.neighborFinset v = C.erase v := by
    have hsub : C.erase v ⊆ G.neighborFinset v := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      exact hs.1 v hv w (mem_erase.mp hw).2 (mem_erase.mp hw).1.symm
    apply Eq.symm
    apply eq_of_subset_of_card_le hsub
    rw [G.card_neighborFinset_eq_degree, card_erase_of_mem hv]
    omega
  constructor
  · intro i hi j hj hij
    exact hs.1 i (mem_erase.mp hi).2 j (mem_erase.mp hj).2 hij
  · intro i hi j hj hij
    by_cases hiv : i = v
    · subst i
      have hw : j ∈ G.neighborFinset v := (G.mem_neighborFinset v j).mpr hij
      rw [hneigh] at hw
      exact hj hw
    by_cases hjv : j = v
    · subst j
      have hw : i ∈ G.neighborFinset v := (G.mem_neighborFinset v i).mpr hij.symm
      rw [hneigh] at hw
      exact hi hw
    have hiC : i ∉ C := fun h => hi (mem_erase.mpr ⟨hiv, h⟩)
    have hjC : j ∉ C := fun h => hj (mem_erase.mpr ⟨hjv, h⟩)
    exact hs.2 i hiC j hjC hij

private lemma split_clique_degree_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hs : IsSplit G C) {n : ℕ} (hn : Fintype.card V = n)
    (r : Resolution (G.lapMatrix ℝ).toEuclideanLin n)
    (hN : 0 < C.card) (hNn : C.card ≤ n)
    (hspec : (C.card : ℝ) ≤ r.value ⟨C.card - 1, by omega⟩) :
    ∀ v ∈ C, C.card ≤ G.degree v := by
  intro v hv
  by_contra! hd
  have hm := split_move_vertex G hs hv hd
  have hl : r.value ⟨C.card - 1, by omega⟩ ≤ ((C.erase v).card : ℝ) :=
    split_upper G hm hn r ⟨C.card - 1, by omega⟩
      (fun w hw => by exact_mod_cast split_degree_upper G hm hw)
      (by rw [card_erase_of_mem hv])
  rw [card_erase_of_mem hv, Nat.cast_sub hN, Nat.cast_one] at hl
  linarith

private lemma degreeCap_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hs : IsSplit G C) (hc : ∀ v ∈ C, C.card ≤ G.degree v) :
    degreeCap G C.card = (C.card : ℝ)^2 + ∑ i : C, rowDegree (crossMatrix G C) i := by
  have hsum : degreeCap G C.card = (C.card : ℝ)^2 + ∑ v : ↥(Cᶜ), (G.degree v : ℝ) := by
    unfold degreeCap
    rw [← Fintype.sum_equiv (splitEquiv C)
      (fun v => ((min (G.degree (splitEquiv C v)) C.card : ℕ) : ℝ)) _ (fun _ => rfl),
      Fintype.sum_sum_type]
    simp only [splitEquiv_inl, splitEquiv_inr]
    have he (v : C) : min (G.degree v) C.card = C.card := min_eq_right (hc v v.2)
    have he' (v : ↥(Cᶜ)) : min (G.degree v) C.card = G.degree v :=
      min_eq_left (split_degree_upper G hs (mem_compl.mp v.2))
    have hl : (∑ v : C, ((min (G.degree v) C.card : ℕ) : ℝ)) = (C.card : ℝ)^2 := by
      have ht (v : C) : ((min (G.degree v) C.card : ℕ) : ℝ) = C.card := congrArg Nat.cast (he v)
      rw [sum_congr rfl (fun v _ => ht v)]
      simp [pow_two]
    have hr : (∑ v : ↥(Cᶜ), ((min (G.degree v) C.card : ℕ) : ℝ)) = ∑ v : ↥(Cᶜ), (G.degree v : ℝ) :=
      sum_congr rfl (fun v _ => congrArg Nat.cast (he' v))
    exact congrArg₂ (· + ·) hl hr
  rw [hsum]
  congr 1
  simp only [split_degree_independent G hs, colDegree, rowDegree]
  rw [sum_comm]

private lemma split_clique_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hs : IsSplit G C) {n : ℕ} (hn : Fintype.card V = n)
    (r : Resolution (G.lapMatrix ℝ).toEuclideanLin n)
    (hN : 0 < C.card) (hNn : C.card < n)
    (hspec : (C.card : ℝ) ≤ r.value ⟨C.card - 1, by omega⟩)
    (hgap : (C.card : ℝ) < r.value ⟨C.card - 1, by omega⟩ ∨
      ∀ v ∉ C, G.degree v < C.card) :
    firstSum r.value C.card ≤ degreeCap G C.card := by
  have hclique := split_clique_degree_ge G hs hn r hN hNn.le hspec
  rw [degreeCap_split G hs hclique]
  obtain ⟨s, he⟩ := split_resolution G hs r
  have hI : 0 < Fintype.card C := by simpa using hN
  have hJ : 0 < Fintype.card ↥(Cᶜ) := by
    simp only [Fintype.card_coe, card_compl]
    omega
  have hdim : Fintype.card (C ⊕ ↥(Cᶜ)) = n := (Fintype.card_congr (splitEquiv C)).trans hn
  rcases hgap with hstrict | hdegrees
  · have hh := split_strict_sum (crossMatrix G C) (crossMatrix_nonneg G C)
      (crossMatrix_le_one G C) hI hdim s (fun i hi => ?_)
    · simpa [he] using hh
    · rw [he]
      simp only [Fintype.card_coe] at hi ⊢
      exact lt_of_lt_of_le hstrict (r.decreasing (by change i.val ≤ C.card - 1; omega))
  · have hδ (v : ↥(Cᶜ)) : colDegree (crossMatrix G C) v ≤ ((C.card - 1 : ℕ) : ℝ) := by
      rw [← split_degree_independent G hs v]
      exact_mod_cast Nat.le_sub_one_of_lt (hdegrees v (mem_compl.mp v.2))
    have hh := split_weak_sum (crossMatrix G C) (crossMatrix_nonneg G C)
      (crossMatrix_le_one G C) hI hJ hδ (by
        simp only [Fintype.card_coe, Nat.cast_sub hN, Nat.cast_one]
        linarith) hdim s (fun i hi => ?_)
    · simpa [he] using hh
    · rw [he]
      simp only [Fintype.card_coe] at hi ⊢
      exact le_trans hspec (r.decreasing (by change i.val ≤ C.card - 1; omega))

private lemma delete_pair_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V)
    (v : V) (hv : v ≠ a ∧ v ≠ b) : (G.deleteEdges {s(a, b)}).degree v = G.degree v := by
  classical
  apply congrArg Finset.card
  ext w
  rw [(G.deleteEdges {s(a, b)}).mem_neighborFinset, G.mem_neighborFinset]
  simp [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, hv.1, hv.2]

private lemma delete_pair_cap_difference {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V)
    (k : ℕ) (ha : G.degree a ≤ k) (hb : G.degree b ≤ k) :
    degreeCap (G.deleteEdges {s(a, b)}) k + (∑ v, (G.degree v : ℝ)) -
      (∑ v, ((G.deleteEdges {s(a, b)}).degree v : ℝ)) = degreeCap G k := by
  classical
  rw [degreeCap, degreeCap, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  by_cases h : v = a ∨ v = b
  · have hv : G.degree v ≤ k := h.elim (fun h => h ▸ ha) (fun h => h ▸ hb)
    have hd : (G.deleteEdges {s(a, b)}).degree v ≤ k :=
      (SimpleGraph.degree_le_of_le (v := v) (SimpleGraph.deleteEdges_le (G := G) {s(a, b)})).trans hv
    rw [min_eq_left hv, min_eq_left hd]
    ring
  · have hv : v ≠ a ∧ v ≠ b := by simpa using h
    rw [delete_pair_degree G a b v hv]
    ring

private lemma delete_pair_edges_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) (hab : G.Adj a b) :
    (G.deleteEdges {s(a, b)}).edgeFinset.card < G.edgeFinset.card := by
  classical
  apply card_lt_card
  apply SimpleGraph.edgeFinset_strict_mono
  apply lt_of_le_of_ne (SimpleGraph.deleteEdges_le (G := G) {s(a, b)})
  intro h
  have hh : (G.deleteEdges {s(a, b)}).Adj a b := by rw [h]; exact hab
  exact (SimpleGraph.deleteEdges_adj.mp hh).2 (by simp)

private def completePart {V : Type*} (G : SimpleGraph V) (C : Finset V) : SimpleGraph V where
  Adj v w := G.Adj v w ∨ (v ∈ C ∧ w ∈ C ∧ v ≠ w)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.2.1, h.1, h.2.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim G.irrefl (fun h => h.2.2 rfl)⟩

private instance completePart_decidable {V : Type*} (G : SimpleGraph V) (C : Finset V) :
    DecidableRel (completePart G C).Adj := fun _ _ => Classical.propDecidable _

private lemma completePart_le {V : Type*}
    (G : SimpleGraph V) (C : Finset V) : G ≤ completePart G C := fun _ _ h => Or.inl h

private lemma completePart_degree_outside {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)
    (v : V) (hv : v ∉ C) : (completePart G C).degree v = G.degree v := by
  classical
  apply congrArg Finset.card
  ext w
  rw [(completePart G C).mem_neighborFinset, G.mem_neighborFinset]
  simp [completePart, hv]

private lemma completePart_cap {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (k : ℕ)
    (hC : ∀ v ∈ C, k ≤ G.degree v) : degreeCap (completePart G C) k = degreeCap G k := by
  classical
  apply sum_congr rfl
  intro v _
  by_cases hv : v ∈ C
  · have hg := hC v hv
    have hh := hg.trans (SimpleGraph.degree_le_of_le (v := v) (completePart_le G C))
    rw [min_eq_right hg, min_eq_right hh]
  · rw [completePart_degree_outside G C v hv]

private lemma completePart_split {V : Type*} (G : SimpleGraph V) (C : Finset V)
    (hC : ∀ v ∉ C, ∀ w ∉ C, ¬G.Adj v w) : IsSplit (completePart G C) C := by
  constructor
  · exact fun v hv w hw h => Or.inr ⟨hv, hw, h⟩
  · intro v hv w hw h
    exact h.elim (hC v hv w hw) (fun h => hv h.1)

private lemma split_degreeCap_step {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hs : IsSplit G C) {k t : ℕ} (hdeg : ∀ v ∉ C, G.degree v < k)
    (hkt : k ≤ t) (htN : t + 1 < C.card) :
    degreeCap G (t + 1) = degreeCap G t + C.card := by
  classical
  rw [degreeCap_step]
  have heq : (univ.filter fun v => t + 1 ≤ G.degree v) = C := by
    ext v
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hv
      by_contra hvc
      have hh := hdeg v hvc
      omega
    · intro hv
      have hh := split_degree_lower G hs hv
      omega
  rw [heq]

private lemma split_degreeCap_last_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hN : 0 < C.card) (hdeg : ∀ v ∉ C, G.degree v < C.card) :
    degreeCap G C.card ≤ degreeCap G (C.card - 1) + C.card := by
  classical
  have hstep := degreeCap_step G (C.card - 1)
  rw [Nat.sub_add_cancel hN] at hstep
  rw [hstep]
  apply add_le_add_right
  apply Nat.cast_le.mpr
  apply card_le_card
  intro v hv
  by_contra hvc
  have hh := hdeg v hvc
  have hg := (mem_filter.mp hv).2
  omega

private lemma split_no_violation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hs : IsSplit G C) {n : ℕ} (hn : Fintype.card V = n)
    (r : Resolution (G.lapMatrix ℝ).toEuclideanLin n)
    {k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    (hdeg : ∀ v ∉ C, G.degree v < k)
    (hlambda : (C.card : ℝ) < r.value ⟨k - 1, by omega⟩)
    (hfail : degreeCap G k < firstSum r.value k) : False := by
  classical
  have hNn : C.card < n := by
    have hh := graph_value_le_card G hn r ⟨k - 1, by omega⟩
    rw [hn] at hh
    exact_mod_cast lt_of_lt_of_le hlambda hh
  have hkN : k ≤ C.card := by
    by_contra! hNk
    have hh := split_upper G hs hn r ⟨k - 1, by omega⟩ (δ := (C.card : ℝ))
      (fun v hv => by exact_mod_cast split_degree_upper G hs hv) (by change C.card ≤ k - 1; omega)
    linarith
  have hN0 : 0 < C.card := lt_of_lt_of_le hk0 hkN
  by_cases heq : k = C.card
  · subst k
    have hb := split_clique_bound G hs hn r hN0 hNn hlambda.le (Or.inl hlambda)
    exact (not_lt_of_ge hb) hfail
  have hkN' : k < C.card := lt_of_le_of_ne hkN heq
  have hex : degreeCap G (C.card - 1) < firstSum r.value (C.card - 1) := by
    have hstep : ∀ t, k ≤ t → t < C.card - 1 →
        degreeCap G t < firstSum r.value t → degreeCap G (t + 1) < firstSum r.value (t + 1) := by
      intro t hkt htN ht
      rw [split_degreeCap_step G hs hdeg hkt (by omega), firstSum_succ r.value (by omega)]
      have hh := split_lower G hs hn r ⟨t, by omega⟩ (by change t + 1 < C.card; omega)
      linarith
    have hind : ∀ t, k ≤ t → t ≤ C.card - 1 → degreeCap G t < firstSum r.value t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => intro _; exact hfail
      | succ t ht ih =>
        intro htN
        exact hstep t ht (by omega) (ih (by omega))
    exact hind (C.card - 1) (by omega) le_rfl
  have hout : ∀ v ∉ C, G.degree v < C.card := fun v hv => (hdeg v hv).trans hkN'
  by_cases hbig : (C.card : ℝ) ≤ r.value ⟨C.card - 1, by omega⟩
  · have hb := split_clique_bound G hs hn r hN0 hNn hbig (Or.inr hout)
    have hcap := split_degreeCap_last_le G hN0 hout
    have hspec := firstSum_succ r.value (show C.card - 1 < n by omega)
    rw [Nat.sub_add_cancel hN0] at hspec
    linarith
  have hsmall : r.value ⟨C.card - 1, by omega⟩ < C.card := lt_of_not_ge hbig
  cases n with
  | zero => omega
  | succ m =>
    let D := Cᶜ
    have hD : D.card = m + 1 - C.card := by simp [D, card_compl, hn]
    have hD0 : 0 < D.card := by omega
    have hDn : D.card < m + 1 := by omega
    let s := Resolution.ofSymmetric (isSymmetric_toEuclideanLin_iff.mpr (Gᶜ.isHermitian_lapMatrix ℝ))
      (finrank_euclideanSpace.trans hn)
    have hvals := graph_complement_values G hn r s
    have hv : (D.card : ℝ) < s.value ⟨D.card - 1, by omega⟩ := by
      let i : Fin m := ⟨D.card - 1, by omega⟩
      have hi : i.rev.castSucc = (⟨C.card - 1, by omega⟩ : Fin (m + 1)) := by
        apply Fin.ext
        simp only [Fin.val_castSucc, Fin.val_rev, i]
        omega
      have hh := hvals.2.2 i
      rw [hi, hn] at hh
      have hDnreal : (D.card : ℝ) = (m + 1 : ℕ) - (C.card : ℝ) := by
        rw [hD, Nat.cast_sub (by omega)]
      change (D.card : ℝ) < s.value i.castSucc
      rw [hh, hDnreal]
      linarith
    have hexc := graph_complement_excess G hn (show C.card - 1 ≤ m by omega) r s
    have hidx : m - (C.card - 1) = D.card := by omega
    rw [hidx] at hexc
    have hf : degreeCap Gᶜ D.card < firstSum s.value D.card := by linarith
    have hb := split_clique_bound Gᶜ (split_complement G hs) hn s hD0 hDn hv.le (Or.inl hv)
    exact (not_lt_of_ge hb) hf

private lemma graph_majorization_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : k ≤ Fintype.card V) : firstSum (graphResolution G).value k ≤ degreeCap G k := by
  let dG : DecidableRel G.Adj := inferInstance
  classical
  have hdG : dG = (fun a b => Classical.propDecidable (G.Adj a b)) := Subsingleton.elim _ _
  change firstSum (@graphResolution V _ _ G dG).value k ≤ @degreeCap V _ G dG k
  rw [hdG]
  suffices h : ∀ k : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      k ≤ Fintype.card V →
      firstSum (graphResolution H).value k ≤ degreeCap H k from
    @h k G (fun a b => Classical.propDecidable (G.Adj a b)) hk
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H _ hk
    suffices he : ∀ e : ℕ, ∀ (F : SimpleGraph V) [DecidableRel F.Adj],
        F.edgeFinset.card = e →
        firstSum (graphResolution F).value k ≤ degreeCap F k by
      exact he H.edgeFinset.card H rfl
    intro e
    induction e using Nat.strong_induction_on with
    | ind e ihe =>
      intro F _ hcard
      by_cases hk0 : k = 0
      · subst k
        simp [firstSum_zero, degreeCap_zero]
      have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      by_cases hkn : k = Fintype.card V
      · subst k
        rw [firstSum_all, trace_matrix_resolution, graph_trace, degreeCap_all]
      have hkn : k < Fintype.card V := lt_of_le_of_ne hk hkn
      by_contra! hfail
      have hprev := ih (k - 1) (by omega) F (by omega)
      have hlambda : ((univ.filter fun v => k ≤ F.degree v).card : ℝ) <
          (graphResolution F).value ⟨k - 1, by omega⟩ := by
        have hspec := firstSum_succ (graphResolution F).value (show k - 1 < Fintype.card V by omega)
        have hcap := degreeCap_step F (k - 1)
        rw [Nat.sub_add_cancel hkpos] at hspec hcap
        linarith
      have hlow : ∀ v, F.degree v ≤ k → ∀ w, F.degree w ≤ k → ¬F.Adj v w := by
        intro v hv w hw hvw
        let D := F.deleteEdges {s(v, w)}
        have hlt : D.edgeFinset.card < e := by
          rw [← hcard]
          exact delete_pair_edges_lt F v w hvw
        have hD := ihe D.edgeFinset.card hlt D rfl
        have hed := graph_edge_sum_le (SimpleGraph.deleteEdges_le (G := F) {s(v, w)}) k hk
        have hcap := delete_pair_cap_difference F v w k hv hw
        change firstSum (graphResolution D).value k ≤ degreeCap D k at hD
        change firstSum (graphResolution F).value k ≤ firstSum (graphResolution D).value k + _ - _ at hed
        change degreeCap D k + _ - _ = degreeCap F k at hcap
        linarith
      let C := univ.filter fun v => k ≤ F.degree v
      let B := completePart F C
      have hC (v : V) : v ∈ C ↔ k ≤ F.degree v := by simp [C]
      have houtside (v : V) (hv : v ∉ C) : F.degree v < k := by
        exact Nat.lt_of_not_ge (fun h => hv ((hC v).mpr h))
      have hB : IsSplit B C := completePart_split F C (fun v hv w hw =>
        hlow v (houtside v hv).le w (houtside w hw).le)
      have hcap : degreeCap B k = degreeCap F k := completePart_cap F C k (fun v hv => (hC v).mp hv)
      have hm : ∀ i, (graphResolution F).value i ≤ (graphResolution B).value i :=
        value_mono (graphResolution F) (graphResolution B) finrank_euclideanSpace
          (graph_quad_mono (completePart_le F C))
      have hfB : degreeCap B k < firstSum (graphResolution B).value k := by
        rw [hcap]
        exact lt_of_lt_of_le hfail (firstSum_mono hm k)
      have hspecB : (C.card : ℝ) < (graphResolution B).value ⟨k - 1, by omega⟩ :=
        lt_of_lt_of_le hlambda (hm _)
      have hdB (v : V) (hv : v ∉ C) : B.degree v < k := by
        rw [completePart_degree_outside F C v hv]
        exact houtside v hv
      exact split_no_violation B hB rfl (graphResolution B) hkpos hkn hdB hspecB hfB

private lemma degreeCap_conjugate {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    degreeCap G k = ∑ i ∈ range k, ((univ.filter fun v => i + 1 ≤ G.degree v).card : ℝ) := by
  induction k with
  | zero => simp [degreeCap_zero]
  | succ k ih => rw [degreeCap_step, sum_range_succ, ih]

private lemma degreeCap_conjugate_fin {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hk : k ≤ Fintype.card V) :
    degreeCap G k = ∑ i : Fin (Fintype.card V) with i.val < k,
      ((univ.filter fun v => i.val + 1 ≤ G.degree v).card : ℝ) := by
  rw [degreeCap_conjugate]
  apply sum_bij (fun i hi => (⟨i, lt_of_lt_of_le (mem_range.mp hi) hk⟩ : Fin (Fintype.card V)))
  · intro i hi
    simp [mem_range.mp hi]
  · intro i hi j hj hij
    exact congrArg Fin.val hij
  · intro i hi
    exact ⟨i.val, mem_range.mpr (mem_filter.mp hi).2, rfl⟩
  · intro i hi
    rfl

end GraphTools

end SpectralBounds

/-- **Grone–Merris theorem** (Bai). The decreasing Laplacian spectrum is majorized by the
conjugate degree sequence. At zero-based index `i`, the conjugate degree counts vertices of
degree at least `i.val + 1`. The inequality holds for each nonempty prefix, and the total sums
are equal. -/
public theorem laplacian_spectrum_majorized {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card V →
      (∑ i : Fin (Fintype.card V) with i.val < k,
        (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i) ≤
      ∑ i : Fin (Fintype.card V) with i.val < k,
        ((Finset.univ.filter fun v : V => i.val + 1 ≤ G.degree v).card : ℝ)) ∧
    (∑ i : Fin (Fintype.card V), (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i) =
      ∑ i : Fin (Fintype.card V),
        ((Finset.univ.filter fun v : V => i.val + 1 ≤ G.degree v).card : ℝ) := by
  have he : (SpectralBounds.graphResolution G).value =
      (G.isHermitian_lapMatrix ℝ).eigenvalues₀ := rfl
  constructor
  · intro k _ hk
    have h := SpectralBounds.graph_majorization_bound G k hk
    rw [SpectralBounds.degreeCap_conjugate_fin G k hk, he] at h
    exact h
  · have h := SpectralBounds.degreeCap_conjugate_fin G (Fintype.card V) le_rfl
    simp only [Fin.is_lt, filter_true] at h
    rw [SpectralBounds.degreeCap_all] at h
    rw [← he, SpectralBounds.trace_matrix_resolution,
      SpectralBounds.graph_trace]
    exact h

private lemma initial_sum_eq_Icc {n k : ℕ} (hk : k ≤ n) (f : ℕ → ℝ) :
    (∑ i : Fin n with i.val < k, f (i.val + 1)) = ∑ j ∈ Icc 1 k, f j := by
  classical
  apply sum_bij (fun i _ => i.val + 1)
  · intro i hi
    have hi' := (mem_filter.mp hi).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i hi j hj h
    apply Fin.ext
    omega
  · intro j hj
    have hj' := mem_Icc.mp hj
    let i : Fin n := ⟨j - 1, by omega⟩
    refine ⟨i, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      dsimp [i]
      omega
    · dsimp [i]
      omega
  · intro i hi
    rfl

/-- One-based form of the Grone–Merris theorem. The first `k` conjugate degrees are summed
over `Finset.Icc 1 k`, where the entry at `j` counts vertices of degree at least `j`.
The prefix inequality includes the empty prefix `k = 0`. -/
public theorem laplacian_spectrum_majorized_one_based {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ k ≤ Fintype.card V,
      (∑ i : Fin (Fintype.card V) with i.val < k,
        (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i) ≤
      ∑ j ∈ Icc 1 k, ((univ.filter fun v : V => j ≤ G.degree v).card : ℝ)) ∧
    (∑ i : Fin (Fintype.card V), (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i) =
      ∑ j ∈ Icc 1 (Fintype.card V),
        ((univ.filter fun v : V => j ≤ G.degree v).card : ℝ) := by
  classical
  let f : ℕ → ℝ := fun j => ((univ.filter fun v : V => j ≤ G.degree v).card : ℝ)
  obtain ⟨h, htotal⟩ := laplacian_spectrum_majorized G
  constructor
  · intro k hk
    by_cases hzero : k = 0
    · subst k
      simp
    · change (∑ i : Fin (Fintype.card V) with i.val < k,
        (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i) ≤ ∑ j ∈ Icc 1 k, f j
      rw [← initial_sum_eq_Icc hk f]
      exact h k (by omega) hk
  · calc
      _ = ∑ i : Fin (Fintype.card V), f (i.val + 1) := htotal
      _ = ∑ j ∈ Icc 1 (Fintype.card V), f j := by
        simpa only [Fin.is_lt, filter_true] using
          (initial_sum_eq_Icc (le_refl (Fintype.card V)) f)

end

end SimpleGraph
