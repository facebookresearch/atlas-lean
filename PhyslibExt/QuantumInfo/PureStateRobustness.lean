/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Mixed.MState
import QuantumInfo.Channels.CPTP
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Generalized robustness of bipartite pure states

## i. Overview

The least noise weight making a bipartite pure state separable is the square of the sum of its
Schmidt coefficients minus one, even when the noise may be entangled. Separable noise attains
the minimum.

## ii. Proof

Average over independent fourth roots of unity on the paired Schmidt coordinates to construct
the separable mixture. For the lower bound, evaluate the mixture in the unnormalized sum of
the paired Schmidt basis vectors. A product state has expectation at most one, as does any
finite convex combination of product states.
-/

noncomputable section
open Matrix Set
open scoped Matrix ComplexOrder Kronecker NNReal RealInnerProductSpace

namespace PhyslibExt.QuantumInfo.PureStateRobustness

/-- Square matrices on one system. -/
private abbrev M (d : Type*) := Matrix d d ℂ
/-- Positive outer product, without any unit-norm requirement. -/
private def outer {d : Type*} (x : d → ℂ) : M d := vecMulVec x (star x)
/-- Joint matrix for an independently prepared pair. -/
private abbrev productMat {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (z : MState a × MState b) := z.1.m ⊗ₖ z.2.m
/-- Nonnegative finite sums of product density matrices. -/
private abbrev cone (a b : Type*) [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] :=
  Submodule.span ℝ≥0 (Set.range (productMat (a := a) (b := b)))

private lemma tr_prod {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (z : MState a × MState b) : (productMat z).trace = 1 := by
  simp [productMat, trace_kronecker, MState.tr']

private lemma rescale {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] {A : M d}
    (h : A.PosSemidef) : ∃ ρ : MState d, A = A.trace.re • ρ.m := by
  let r := A.trace.re
  have hr := (Complex.nonneg_iff.mp h.trace_nonneg).1
  by_cases h0 : r = 0
  · have zero : A.trace = 0 := Complex.ext h0 (Complex.nonneg_iff.mp h.trace_nonneg).2.symm
    have az := h.trace_eq_zero_iff.mp zero
    exact ⟨MState.uniform, by simp [az]⟩
  · have p := h.smul (inv_nonneg.mpr hr)
    let ρ : MState d := ⟨⟨r⁻¹ • A, p.isHermitian⟩, HermitianMat.zero_le_iff.mpr p, by
      change (r⁻¹ • A).trace.re = 1
      simpa only [trace_smul, Complex.real_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] using inv_mul_cancel₀ h0⟩
    exact ⟨ρ, by change _ = r • r⁻¹ • A; rw [smul_smul, mul_inv_cancel₀ h0, one_smul]⟩

private lemma scale_mem {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    {A : M (a × b)} (r : ℝ) (hr : 0 ≤ r) (h : A ∈ cone a b) : r • A ∈ cone a b :=
  (cone a b).smul_mem (⟨r, hr⟩ : ℝ≥0) h

private lemma product_mem {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [Nonempty a] [Nonempty b] {A : M a} {B : M b} (p : A.PosSemidef) (q : B.PosSemidef) :
    A ⊗ₖ B ∈ cone a b := by
  obtain ⟨ρ, h⟩ := rescale p; obtain ⟨σ, k⟩ := rescale q
  have eq := congrArg₂ (fun X : M a ↦ fun Y : M b ↦ X ⊗ₖ Y) h k
  simp only [smul_kronecker, kronecker_smul, smul_smul] at eq
  rw [eq]; exact scale_mem _ (mul_nonneg (Complex.nonneg_iff.mp q.trace_nonneg).1
    (Complex.nonneg_iff.mp p.trace_nonneg).1) (Submodule.subset_span (Set.mem_range_self (ρ, σ)))

-- Normalize a finite positive sum of product states, collecting repeated pairs in its support.
private lemma extract {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [Nonempty a] [Nonempty b] {A : M (a × b)} (h : A ∈ cone a b) :
    ∃ σ : MState (a × b), σ.IsSeparable ∧ A = A.trace.re • σ.m := by
  classical
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  let F := f.support
  let w (i : F) : ℝ := f i.val
  have hm : ∑ i : F, w i • productMat i.val = A :=
    (Finset.sum_coe_sort f.support (fun i ↦ (f i : ℝ) • productMat i)).trans hf
  have sum : ∑ i : F, w i = A.trace.re := by
    simpa only [trace_sum, Complex.re_sum, trace_smul, tr_prod, Complex.real_smul, smul_eq_mul,
      mul_one, Complex.ofReal_re] using congrArg (fun Y : M (a × b) ↦ Y.trace.re) hm
  have p : A.PosSemidef := by
    rw [← hm]; exact Matrix.posSemidef_sum _ (fun i _ ↦
      (i.val.1.psd.kronecker i.val.2.psd).smul (f i.val).2)
  by_cases h0 : A.trace.re = 0
  · have az := p.trace_eq_zero_iff.mp (Complex.ext h0 (Complex.nonneg_iff.mp p.trace_nonneg).2.symm)
    refine ⟨_, MState.IsSeparable_prod (MState.uniform (d := a)) (MState.uniform (d := b)), ?_⟩
    simp [az]
  obtain ⟨σ, eq⟩ := rescale p
  refine ⟨σ, ?_, eq⟩
  let v : ProbDistribution F := ProbDistribution.mk' (fun i ↦ A.trace.re⁻¹ * w i)
    (fun i ↦ mul_nonneg (inv_nonneg.mpr (Complex.nonneg_iff.mp p.trace_nonneg).1) (f i.val).2)
    (by rw [← Finset.mul_sum, sum, inv_mul_cancel₀ h0])
  have sigma : σ.m = A.trace.re⁻¹ • A := by
    simpa only [smul_smul, inv_mul_cancel₀ h0, one_smul] using
      (congrArg (fun X : M (a × b) ↦ A.trace.re⁻¹ • X) eq).symm
  refine ⟨F, v, ?_⟩; apply Subtype.ext
  let g (i : F) : HermitianMat (a × b) ℂ := (v i : ℝ) • i.val.1.M.kronecker i.val.2.M
  refine Eq.trans ?_ (HermitianMat.mat_finset_sum g Finset.univ).symm
  change σ.m = ∑ i : F, (A.trace.re⁻¹ * w i) • productMat i.val
  rw [sigma]; conv_lhs => rhs; rw [← hm]
  simp only [Finset.smul_sum, smul_smul]

/-- The vector with amplitudes $s_i$ on the matching pairs and zero elsewhere. -/
private def diagVec {ι : Type*} [DecidableEq ι] (s : ι → ℝ) (p : ι × ι) : ℂ :=
  if p.1 = p.2 then s p.1 else 0

/-- Unnormalized noise supported on the mismatched Schmidt basis pairs. -/
private def noise {ι : Type*} [DecidableEq ι] (s : ι → ℝ) : M (ι × ι) :=
  diagonal (fun p ↦ if p.1 = p.2 then 0 else (s p.1 : ℂ) * (s p.2 : ℂ))

/-- The four fourth roots of unity. -/
private def phase : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]
/-- Activate one phase factor only at its specified coordinate. -/
private def loc {ι : Type*} [DecidableEq ι] (u v : ι) (x : Fin 4) := if u = v then phase x else 1

-- Only two index pairings survive the independent fourth-root average.
private lemma phase_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (i j k l : ι) :
    ∑ z : ι → Fin 4, phase (z i) * star (phase (z j)) * star (phase (z k)) * phase (z l) =
      if (i = j ∧ k = l) ∨ (i = k ∧ j = l) then (Fintype.card (ι → Fin 4) : ℂ) else 0 := by
  classical
  let f (u : ι) (x : Fin 4) := loc i u x * star (loc j u x) * star (loc k u x) * loc l u x
  have expand (z : ι → Fin 4) : ∏ u, f u (z u) =
      phase (z i) * star (phase (z j)) * star (phase (z k)) * phase (z l) := by
    have single (a) : ∏ u, loc a u (z u) = phase (z a) := Fintype.prod_ite_eq _ _
    simp only [f, Finset.prod_mul_distrib, ← star_prod, single]
  rw [show (∑ z : ι → Fin 4, phase (z i) * star (phase (z j)) * star (phase (z k)) * phase (z l)) =
      ∑ z : ι → Fin 4, ∏ u, f u (z u) from Finset.sum_congr rfl fun z _ ↦ (expand z).symm,
    ← Fintype.prod_sum]
  let balanced (u : ι) := ((if i = u then 1 else 0 : ℕ) + (if l = u then 1 else 0)) =
    ((if j = u then 1 else 0) + (if k = u then 1 else 0))
  have local_sum (u) : ∑ x, f u x = if balanced u then 4 else 0 := by
    by_cases hi : i = u <;> by_cases hj : j = u <;> by_cases hk : k = u <;> by_cases hl : l = u <;>
      norm_num [f, loc, phase, balanced, hi, hj, hk, hl, Fin.sum_univ_four, Complex.I_sq]
  simp_rw [local_sum]
  by_cases matchPair : (i = j ∧ k = l) ∨ (i = k ∧ j = l)
  · have all (u) : balanced u := by
      rcases matchPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [balanced, add_comm]
    simp [all, matchPair]
  · have bad : ∃ u, ¬balanced u := by
      by_contra! h; have hi := h i; have hl := h l; simp only [balanced] at hi hl
      apply matchPair; grind
    obtain ⟨u, hu⟩ := bad; simp only [matchPair, ite_false]
    apply Finset.prod_eq_zero (Finset.mem_univ u)
    simp only [hu, ite_false]

/-- Unnormalized amplitudes on the first factor in the phase average. -/
private def leftAmp {ι : Type*} (s : ι → ℝ) (z : ι → Fin 4) (i : ι) : ℂ :=
  (Real.sqrt (s i) : ℂ) * phase (z i)
/-- The other factor uses conjugate phases. -/
private def rightAmp {ι : Type*} (s : ι → ℝ) (z : ι → Fin 4) (i : ι) : ℂ :=
  (Real.sqrt (s i) : ℂ) * star (phase (z i))

private lemma average {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    outer (diagVec s) + noise s = (Fintype.card (ι → Fin 4) : ℝ)⁻¹ •
      ∑ z : ι → Fin 4, outer (leftAmp s z) ⊗ₖ outer (rightAmp s z) := by
  let w (i) : ℂ := Real.sqrt (s i)
  have w2 (i) : w i * w i = (s i : ℂ) := by dsimp [w]; exact_mod_cast Real.mul_self_sqrt (hs i)
  ext ⟨i, j⟩ ⟨k, l⟩
  have factor (z : ι → Fin 4) : (outer (leftAmp s z) ⊗ₖ outer (rightAmp s z)) (i, j) (k, l) =
      (w i * w j * w k * w l) *
        (phase (z i) * star (phase (z j)) * star (phase (z k)) * phase (z l)) := by
    simp [outer, leftAmp, rightAmp, w, vecMulVec_apply, Matrix.kroneckerMap_apply]; ring
  simp only [Matrix.smul_apply, Matrix.sum_apply, factor, ← Finset.mul_sum, phase_sum,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  by_cases a : i = j
  · subst j; by_cases b : k = l
    · subst l; simp only [true_or, and_self, ite_true]
      simp [outer, diagVec, noise, vecMulVec_apply,
        diagonal_apply, mul_assoc,
        show w i * (w i * (w k * w k)) = (s i : ℂ) * s k by rw [w2, ← mul_assoc, w2]]
      field_simp
    · simp [outer, diagVec, noise, vecMulVec_apply, diagonal_apply, b, Prod.mk.injEq]; grind
  · by_cases b : i = k ∧ j = l
    · obtain ⟨rfl, rfl⟩ := b; simp only [or_true, and_self, ite_true]
      have sq : w i * w j * w i * w j = (s i : ℂ) * s j := by
        calc _ = (w i * w i) * (w j * w j) := by ring
             _ = _ := by rw [w2, w2]
      rw [sq]; simp [outer, diagVec, noise, vecMulVec_apply, a, mul_comm, mul_assoc]
    · simp [outer, diagVec, noise, vecMulVec_apply, a, b, Prod.mk.injEq]

/-- Embed a matrix written in paired Schmidt coordinates in the physical product space. -/
private abbrev lift {a b ι : Type*} [Fintype ι] (U : Matrix a ι ℂ) (V : Matrix b ι ℂ) :=
  MatrixMap.conj (U ⊗ₖ V)

private lemma lift_product {a b ι : Type*} [Fintype ι] (U : Matrix a ι ℂ) (V : Matrix b ι ℂ)
    (A B : M ι) : lift U V (A ⊗ₖ B) = (U * A * Uᴴ) ⊗ₖ (V * B * Vᴴ) := by
  change (U ⊗ₖ V) * (A ⊗ₖ B) * (U ⊗ₖ V)ᴴ = _
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

private lemma lift_mem {a b ι : Type*} [Fintype ι] [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] [Nonempty a] [Nonempty b] (U : Matrix a ι ℂ) (V : Matrix b ι ℂ)
    (A B : M ι) (p : A.PosSemidef) (q : B.PosSemidef) : lift U V (A ⊗ₖ B) ∈ cone a b := by
  rw [lift_product]
  exact product_mem (p.mul_mul_conjTranspose_same _) (q.mul_mul_conjTranspose_same _)

private lemma raw_terms {a b ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] [Nonempty a] [Nonempty b] (U : Matrix a ι ℂ) (V : Matrix b ι ℂ)
    (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    lift U V (outer (diagVec s) + noise s) ∈ cone a b ∧ lift U V (noise s) ∈ cone a b := by
  have realMap (r : ℝ) (A : M (ι × ι)) : lift U V (r • A) = r • lift U V A := by
    exact ((lift U V).restrictScalars ℝ).map_smul r A
  constructor
  · rw [average s hs, realMap, map_sum]; apply scale_mem _ (by positivity)
    apply Submodule.sum_mem; intro z _
    exact lift_mem U V _ _ (.outer_self_conj _) (.outer_self_conj _)
  · let v (p : ι × ι) := if p.1 = p.2 then 0 else s p.1 * s p.2
    have decomp : noise s = ∑ p : ι × ι, v p •
        ((single p.1 p.1 1 : M ι) ⊗ₖ (single p.2 p.2 1 : M ι)) := by
      simp only [single_kronecker_single, smul_single, Complex.real_smul, mul_one,
        Prod.mk.eta, sum_single_eq_diagonal]
      unfold noise; congr 1; funext p; by_cases h : p.1 = p.2 <;> simp [v, h]
    rw [decomp, map_sum]; apply Submodule.sum_mem; intro p _; rw [realMap]
    apply scale_mem _
    · dsimp [v]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (hs _) (hs _)
    · exact lift_mem U V _ _
        ((Matrix.PosSemidef.stdBasisMatrix_iff_eq _ _ (zero_lt_one' ℂ)).mpr rfl)
        ((Matrix.PosSemidef.stdBasisMatrix_iff_eq _ _ (zero_lt_one' ℂ)).mpr rfl)

private lemma trace_total {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) :
    (outer (diagVec s) + noise s).trace = ((∑ i, s i : ℝ) : ℂ) ^ 2 := by
  have entry (i j : ι) : (outer (diagVec s) + noise s) (i, j) (i, j) = (s i : ℂ) * s j := by
    by_cases h : i = j <;> simp [outer, diagVec, noise, vecMulVec_apply, h]
  simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type, entry]; push_cast
  rw [sq, Finset.sum_mul]; simp only [Finset.mul_sum]

private lemma kron_iso {a b ι : Type*} [Fintype a] [Fintype b] [DecidableEq ι]
    (U : Matrix a ι ℂ) (V : Matrix b ι ℂ) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hu, hv, one_kronecker_one]

private lemma trace_lift {a d : Type*} [Fintype a] [Fintype d] [DecidableEq d] (Z : Matrix a d ℂ)
    (h : Zᴴ * Z = 1) (A : M d) : (MatrixMap.conj Z A).trace = A.trace := by
  change (Z * A * Zᴴ).trace = _; rw [trace_mul_cycle, h, one_mul]

-- Compression to an orthonormal family cannot increase the trace of a positive matrix.
private lemma trace_compress {a ι : Type*} [Fintype a] [Fintype ι] [DecidableEq ι]
    (U : Matrix a ι ℂ) (h : Uᴴ * U = 1) (A : M a) (p : A.PosSemidef) :
    (Uᴴ * A * U).trace.re ≤ A.trace.re := by
  classical
  let P := U * Uᴴ
  let E := 1 - P
  have sq : P * P = P := by
    change U * Uᴴ * (U * Uᴴ) = _; rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, h, Matrix.one_mul]
  have herm : Eᴴ = E := by simp [E, P, conjTranspose_sub, conjTranspose_mul]
  have ee : E * E = E := by
    dsimp [E]; rw [mul_sub, mul_one, sub_mul, one_mul, sq, sub_self, sub_zero]
  have id : (E * A * Eᴴ).trace = A.trace - (Uᴴ * A * U).trace := by
    rw [herm, trace_mul_cycle, ee]; dsimp only [E, P]
    rw [sub_mul, one_mul, trace_sub, trace_mul_cycle Uᴴ A U]
  have pos := (Complex.nonneg_iff.mp (p.mul_mul_conjTranspose_same E).trace_nonneg).1
  rw [id, Complex.sub_re] at pos; linarith

/-- Expectation in the unnormalized vector $\sum_i |ii\rangle$ in Schmidt coordinates. -/
private def test {ι : Type*} [Fintype ι] : M (ι × ι) →ₗ[ℝ] ℝ where
  toFun X := ∑ i, ∑ j, (X (i, i) (j, j)).re
  map_add' X Y := by simp [Finset.sum_add_distrib]
  map_smul' r X := by simp [Matrix.smul_apply, Complex.real_smul, Complex.mul_re, Finset.mul_sum]

private lemma test_pos {ι : Type*} [Fintype ι] (X : M (ι × ι)) (p : X.PosSemidef) :
    0 ≤ test X := by
  classical
  have h := (Complex.nonneg_iff.mp (p.dotProduct_mulVec_nonneg (diagVec (fun _ : ι ↦ 1)))).1
  simpa [test, dotProduct, mulVec, Fintype.sum_prod_type, diagVec, Finset.mul_sum, ite_mul, mul_ite,
    Complex.re_sum] using h

private lemma test_product {ι : Type*} [Fintype ι] (X Y : M ι)
    (p : X.PosSemidef) (q : Y.PosSemidef) :
    test (X ⊗ₖ Y) ≤ X.trace.re * Y.trace.re := by
  let A : HermitianMat ι ℂ := ⟨X, p.isHermitian⟩
  let B : HermitianMat ι ℂ := ⟨Yᵀ, q.transpose.isHermitian⟩
  have e := HermitianMat.inner_le_mul_trace (A := A) (B := B)
    (HermitianMat.zero_le_iff.mpr p) (HermitianMat.zero_le_iff.mpr q.transpose)
  change (X * Yᵀ).trace.re ≤ X.trace.re * Yᵀ.trace.re at e
  simpa [test, Matrix.trace, Matrix.mul_apply, Matrix.kroneckerMap_apply, Complex.re_sum] using e

/-- Compress to the paired bases and evaluate the Schmidt-coordinate witness. -/
private abbrev witness {ι a b : Type*} [Fintype ι] [Fintype a] [Fintype b]
    (U : Matrix a ι ℂ) (V : Matrix b ι ℂ) :=
  test.comp ((MatrixMap.conj (U ⊗ₖ V)ᴴ).restrictScalars ℝ)

private lemma cut_apply {ι a b : Type*} [Fintype ι] [Fintype a] [Fintype b]
    (U : Matrix a ι ℂ) (V : Matrix b ι ℂ) (X : M (a × b)) :
    witness U V X = test ((U ⊗ₖ V)ᴴ * X * (U ⊗ₖ V)) := by
  change test ((U ⊗ₖ V)ᴴ * X * (U ⊗ₖ V)ᴴᴴ) = _; rw [conjTranspose_conjTranspose]

private lemma witness_sep {ι a b : Type*} [Fintype ι] [DecidableEq ι] [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (U : Matrix a ι ℂ) (V : Matrix b ι ℂ)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (ρ : MState (a × b)) (sep : ρ.IsSeparable) :
    witness U V ρ.m ≤ 1 := by
  obtain ⟨F, w, eq⟩ := sep
  have rep : ρ.m = ∑ z : F, (w z : ℝ) • productMat z.val := by
    simpa only [HermitianMat.mat_finset_sum, HermitianMat.mat_smul, HermitianMat.kronecker_mat,
      MState.mat_M] using congrArg HermitianMat.mat eq
  have each (z : F) : witness U V (productMat z.val) ≤ 1 := by
    rw [cut_apply, conjTranspose_kronecker]; unfold productMat
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    have p := z.val.1.psd.conjTranspose_mul_mul_same U
    have q := z.val.2.psd.conjTranspose_mul_mul_same V
    have tu := trace_compress U hu _ z.val.1.psd; have tv := trace_compress V hv _ z.val.2.psd
    rw [MState.tr', Complex.one_re] at tu tv
    exact (test_product _ _ p q).trans <| (mul_le_mul_of_nonneg_right tu
      (Complex.nonneg_iff.mp q.trace_nonneg).1).trans (by simpa using tv)
  rw [rep, map_sum]; calc
    _ ≤ ∑ i : F, (w i : ℝ) := Finset.sum_le_sum fun i _ ↦ by
      rw [map_smul, smul_eq_mul]; exact mul_le_of_le_one_right Prob.zero_le_coe (each _)
    _ = _ := w.normalized

/-- **A separable mixture at noise weight $t$.** The nonnegative weight $t$ is feasible with
noise state $\tau$ when $(\rho+t\tau)/(1+t)$ is separable. The noise need not be separable.

Source: M. Steiner, *Generalized robustness of entanglement*, Phys. Rev. A 67 (2003), no. 5,
054305, [DOI](https://doi.org/10.1103/PhysRevA.67.054305), read in
[arXiv:quant-ph/0304009v2, §II, Eq. (2), p. 2](https://arxiv.org/pdf/quant-ph/0304009v2#page=2).
Here $t=(1-a)/a$ in Steiner's notation. -/
@[expose] public def FeasibleNoise {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (ρ τ : MState (a × b)) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∃ σ : MState (a × b), σ.IsSeparable ∧ ρ.m + t • τ.m = (1 + t) • σ.m

/-- **Generalized robustness of a pure state.** Let $\psi=\sum_i s_i U_i\otimes V_i$ be a
normalized bipartite ket in Schmidt form: the two column families are orthonormal, $s_i\ge0$,
and $\sum_i s_i^2=1$. The least $t\ge0$ such that $(|\psi\rangle\langle\psi|+t\tau)/(1+t)$
is separable for some density state $\tau$ is $(\sum_i s_i)^2-1$. A separable $\tau$ attains it.

Source: M. Steiner, *Generalized robustness of entanglement*, Phys. Rev. A 67 (2003), no. 5,
054305, [DOI](https://doi.org/10.1103/PhysRevA.67.054305), read in
[arXiv:quant-ph/0304009v2, §II](https://arxiv.org/pdf/quant-ph/0304009v2#page=2),
Eqs. (1)–(2) on p. 2, Theorem 3 on p. 3, and the discussion on p. 7. Steiner attributes the
separable-noise formula to Vidal and Tarrach [1] and notes
independent work by Harrow and Nielsen [9] in §III (neither read). The rectangular extension
and the finite phase decomposition are proved here. -/
public theorem isLeast_pure {a b ι : Type*} [Fintype a] [Fintype b] [Fintype ι] [DecidableEq a]
    [DecidableEq b] [DecidableEq ι] [Nonempty a] [Nonempty b] (ψ : Ket (a × b))
    (U : Matrix a ι ℂ) (V : Matrix b ι ℂ) (s : ι → ℝ) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (hs : ∀ i, 0 ≤ s i) (schmidt : ∀ i j, ψ (i, j) = ∑ k, (s k : ℂ) * U i k * V j k) :
    IsLeast {t : ℝ | ∃ τ, FeasibleNoise (MState.pure ψ) τ t} ((∑ i, s i) ^ 2 - 1) ∧
      ∃ τ, τ.IsSeparable ∧ FeasibleNoise (MState.pure ψ) τ ((∑ i, s i) ^ 2 - 1) := by
  classical
  let S := ∑ i, s i
  let Z := U ⊗ₖ V
  let P := outer (diagVec s)
  let N := lift U V (noise s)
  let F := lift U V (P + noise s)
  have iso : Zᴴ * Z = 1 := kron_iso U V hu hv
  have amps : ψ.vec = Z *ᵥ diagVec s := by
    funext ⟨i, j⟩; change ψ (i, j) = _; rw [schmidt]; simp [Z, mulVec, dotProduct, diagVec,
      Fintype.sum_prod_type, kroneckerMap_apply, mul_comm, mul_left_comm]
  have rho : (MState.pure ψ).m = lift U V P := by
    have e : (MState.pure ψ).m = outer ψ.vec := by ext i j; rw [MState.pure_apply]; rfl
    rw [e, amps]; change _ = Z * P * Zᴴ
    rw [show Z * P = vecMulVec (Z *ᵥ diagVec s) (star (diagVec s)) by
      apply mul_vecMulVec, vecMulVec_mul, ← star_mulVec]; rfl
  have decomp : F = (MState.pure ψ).m + N := by rw [rho]; exact map_add ..
  have traceF : F.trace.re = S ^ 2 := by
    change (MatrixMap.conj Z (P + noise s)).trace.re = _; rw [trace_lift _ iso, trace_total]
    norm_cast
  have traceN : N.trace.re = S ^ 2 - 1 := by
    rw [decomp, trace_add, Complex.add_re, MState.tr', Complex.one_re] at traceF; linarith
  obtain ⟨f, n⟩ := raw_terms U V s hs
  obtain ⟨σ, sepσ, eσ⟩ := extract f
  obtain ⟨τ, sepτ, eτ⟩ := extract n
  have posN : N.PosSemidef := by
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    apply Matrix.PosSemidef.diagonal; intro i; dsimp [noise]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by exact_mod_cast hs i.1) (by exact_mod_cast hs i.2)
  have ok : FeasibleNoise (MState.pure ψ) τ (S ^ 2 - 1) := by
    refine ⟨traceN ▸ (Complex.nonneg_iff.mp posN.trace_nonneg).1, σ, sepσ, ?_⟩
    change F = F.trace.re • σ.m at eσ; change N = N.trace.re • τ.m at eτ
    rw [traceN] at eτ; rw [traceF] at eσ; rw [← eτ, ← decomp]; convert eσ using 2; ring
  refine ⟨⟨⟨τ, ok⟩, ?_⟩, τ, sepτ, ok⟩
  rintro t ⟨ν, ht, μ, sepμ, em⟩
  have bound := witness_sep U V hu hv μ sepμ
  have nonneg : 0 ≤ witness U V ν.m := by
    rw [cut_apply]; exact test_pos _ (ν.psd.conjTranspose_mul_mul_same _)
  have pureVal : witness U V (MState.pure ψ).m = S ^ 2 := by
    rw [cut_apply, rho]; change test (Zᴴ * (Z * P * Zᴴ) * Z) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, iso, Matrix.one_mul,
      Matrix.mul_assoc, iso, Matrix.mul_one]
    simpa [P, test, outer, diagVec, vecMulVec_apply, S, sq, Finset.sum_mul, Finset.mul_sum,
      Complex.mul_re]
      using (Finset.sum_comm (f := fun i j ↦ s i * s j) (s := Finset.univ) (t := Finset.univ))
  have val := congrArg (witness U V) em
  simp only [map_add, map_smul, smul_eq_mul, pureVal] at val
  have rhs := mul_le_mul_of_nonneg_left bound (by linarith : 0 ≤ 1 + t)
  nlinarith [mul_nonneg ht nonneg]

end PhyslibExt.QuantumInfo.PureStateRobustness
