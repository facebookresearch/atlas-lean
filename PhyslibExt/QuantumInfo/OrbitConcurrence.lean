/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Mixed.MState
public import QuantumInfo.States.Pure.Qubit
public import QuantumInfo.Operators.Unitary
import MathlibExt.Analysis.InnerProductSpace.CourantFischer
import MathlibExt.LinearAlgebra.Matrix.ComplexSVD
import PhyslibExt.QuantumInfo.TraceNormDuality
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Algebra.Order.Rearrangement

/-!
# The Wootters concurrence formula on a global two-qubit orbit

## i. A three-dimensional compression

The three smaller singular values control the negative terms in the formula. Restricting the
sandwich to its last three right singular vectors turns their sum into a trace norm. Two polar
factorizations and eigenvalue interlacing give the sharp lower bound for that sum.

## ii. Attainment

A unitary mapping the ordered state eigenbasis to two Bell vectors and two computational basis
vectors attains the maximum. No eigenvalue needs to be strictly positive.
-/

noncomputable section
open Matrix WithLp
open scoped Matrix ComplexOrder MatrixOrder Kronecker InnerProductSpace
open MathlibExt.Analysis.InnerProductSpace.CourantFischer
namespace PhyslibExt.QuantumInfo.OrbitConcurrence

/-- Euclidean space in spectral coordinates. -/
private abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)
/-- Square complex matrices in spectral coordinates. -/
private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
/-- Ordered eigenvalues indexed in actual decreasing order, rather than reindexed by a
noncanonical equivalence between the entry index and `Fin`. -/
private abbrev ev {n : ℕ} {A : M n} (h : A.IsHermitian) : Fin n → ℝ :=
  (isSymmetric_toEuclideanLin_iff.mpr h).eigenvalues (by simp)
private lemma t_mul {m n p} (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin p) ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := Matrix.toLpLin_mul_same ..
private lemma compress {H : M 4} (h : H.IsHermitian) (T : Matrix (Fin 4) (Fin 3) ℂ)
    (ht : Tᴴ * T = 1) (k : Fin 3) : ev h k.succ ≤ ev (isHermitian_conjTranspose_mul_mul T h) k := by
  let A := H.toEuclideanLin; let F := T.toEuclideanLin; let B := (Tᴴ * H * T).toEuclideanLin
  have isom : F.adjoint ∘ₗ F = LinearMap.id := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← t_mul, ht]; exact Matrix.toLpLin_one ..
  have isInner (x y : E 3) : inner ℂ (F x) (F y) = inner ℂ x y := by
    rw [← LinearMap.adjoint_inner_left]
    exact congrArg (fun z ↦ inner ℂ z y) (DFunLike.congr_fun isom x)
  let f := F.isometryOfInner isInner
  have bh : B.IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_mul T h)
  have ah : A.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr h
  -- The smaller matrix has the same Rayleigh form as the large one on the isometric image.
  have rb (x : E 3) : rayleighForm B x = rayleighForm A (F x) := by
    dsimp only [B, A, rayleighForm]
    rw [t_mul, t_mul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left]; rfl
  obtain ⟨W, wd, wb, _⟩ := exists_tail_submodule bh (show Module.finrank ℂ (E 3) = 3 by simp) k.isLt
  have dim : Module.finrank ℂ (W.map F) = 4 - (k.val + 1) := by
    have eq := (Submodule.equivMapOfInjective F f.injective W).finrank_eq; omega
  obtain ⟨x, hx, h1, hg⟩ := exists_unit_ge_of_submodule ah (show Module.finrank ℂ (E 4) = 4 by simp)
    (show k.val + 1 < 4 by omega) (W.map F) dim
  obtain ⟨y, hy, rfl⟩ := hx; have hn : ‖y‖ = 1 := (f.norm_map y).symm.trans h1
  exact hg.trans ((rb y).symm.trans_le (wb y hy hn))


/-- Unitary matrices of the indicated size. -/
private abbrev U (n : ℕ) := unitaryGroup (Fin n) ℂ
/-- Diagonal matrix with the supplied real entries. -/
private abbrev D {n : ℕ} (r : Fin n → ℝ) : M n := diagonal (fun i ↦ (r i : ℂ))
/-- Spectral expansion with eigenvector columns u. -/
private abbrev spec {n : ℕ} (u : U n) (r : Fin n → ℝ) := u.val * D r * u.valᴴ
private lemma uleft {n} (u : U n) : u.valᴴ * u.val = 1 := mem_unitaryGroup_iff'.mp u.2
private lemma uright {n} (u : U n) : u.val * u.valᴴ = 1 := mem_unitaryGroup_iff.mp u.2
private lemma diagH {n} (r : Fin n → ℝ) : (D r).IsHermitian := by
  ext i j; by_cases h : i = j <;> simp [D, conjTranspose_apply, h, Ne.symm]
private lemma diag_sq {n} (r : Fin n → ℝ) : D r * D r = D (fun i ↦ r i ^ 2) := by
  rw [D, diagonal_mul_diagonal]; congr 1; funext i; push_cast; ring
private lemma specH {n} (u : U n) (r : Fin n → ℝ) : (spec u r).IsHermitian :=
  isHermitian_mul_mul_conjTranspose u.val (diagH r)
private lemma spec_sq {n} (u : U n) (r : Fin n → ℝ) :
    spec u r * spec u r = spec u (fun i ↦ r i ^ 2) := by
  dsimp only [spec]; rw [← diag_sq]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc u.valᴴ u.val, uleft, Matrix.one_mul]
/-- The reindexing implicit in Mathlib's index-typed eigenvalues. -/
private noncomputable def eigenIndex (n : ℕ) : Equiv.Perm (Fin n) :=
  (finCongr (Fintype.card_fin n).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))
private lemma order_eigs {n} {A : M n} (h : A.IsHermitian) :
    h.eigenvalues ∘ eigenIndex n = ev h := by
  let T := A.toEuclideanLin; let ht : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr h
  have cast_ev {a b : ℕ} (ha : Module.finrank ℂ (E n) = a) (e : a = b) (i : Fin b) :
      ht.eigenvalues ha (finCongr e.symm i) = ht.eigenvalues (ha.trans e) i := by subst b; rfl
  funext i; simp only [Function.comp_apply, IsHermitian.eigenvalues, eigenIndex,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  exact cast_ev finrank_euclideanSpace (Fintype.card_fin n) i
private lemma eig_spec {n} {A : M n} (h : A.IsHermitian) (u : U n) (r : Fin n → ℝ)
    (hr : Antitone r) (e : A = spec u r) : ev h = r := by
  obtain ⟨p, hp⟩ := h.eigenvalues_eq_of_unitary_similarity_diagonal u.2 e
  rw [← order_eigs h, ← hp]; apply Tuple.unique_antitone
  · rw [order_eigs]; exact LinearMap.IsSymmetric.eigenvalues_antitone ..
  · rwa [hp]
/-- Inclusion of three coordinate columns. -/
private def incl (f : Fin 3 → Fin 4) : Matrix (Fin 4) (Fin 3) ℂ :=
  of fun i j ↦ if i = f j then 1 else 0
private lemma incl_iso (f : Fin 3 → Fin 4) (hf : Function.Injective f) :
    (incl f)ᴴ * incl f = 1 := by
  ext i j; simp [incl, Matrix.mul_apply, conjTranspose_apply, apply_ite,
    Matrix.one_apply, hf.eq_iff]
  split_ifs <;> simp_all [eq_comm]
private lemma diag_incl (f : Fin 3 → Fin 4) (r : Fin 4 → ℝ) :
    D r * incl f = incl f * D (r ∘ f) := by
  ext i j; rw [Matrix.diagonal_mul, Matrix.mul_diagonal]; by_cases h : i = f j <;> simp [incl, h]
private lemma iso_mul {k m n} {A : Matrix (Fin k) (Fin m) ℂ} {B : Matrix (Fin m) (Fin n) ℂ}
    (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) : (A * B)ᴴ * (A * B) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A, ha, Matrix.one_mul, hb]
private lemma polar (X : Matrix (Fin 4) (Fin 3) ℂ) :
    ∃ (J : Matrix (Fin 4) (Fin 3) ℂ) (u : U 3) (r : Fin 3 → ℝ),
      Jᴴ * J = 1 ∧ Antitone r ∧ (∀ i, 0 ≤ r i) ∧ X = J * spec u r := by
  obtain ⟨v, u, r, hp, ha, _, de⟩ := Matrix.exists_unitaryGroup_rectangularDiagonal_antitone 4 3 X
  let I := incl Fin.castSucc; let J := v.val * I * u.valᴴ
  have hi : Iᴴ * I = 1 := incl_iso _ (Fin.castSucc_injective _)
  have hu : (u.valᴴ)ᴴ * u.valᴴ = 1 := by rw [conjTranspose_conjTranspose, uright]
  have re : of (fun (i : Fin 4) (j : Fin 3) ↦ if i.val = j.val then (r j : ℂ) else 0) =
        I * D r := by
    ext i j; rw [Matrix.mul_diagonal]
    by_cases e : i = j.castSucc <;> simp [I, incl, e, Fin.ext_iff] at *
  refine ⟨J, u, r, iso_mul (iso_mul (uleft v) hi) hu, ha, hp, ?_⟩
  rw [de, re, Matrix.star_eq_conjTranspose]
  dsimp only [J, spec]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc u.valᴴ u.val, uleft, Matrix.one_mul]
private lemma lower_polar (r : Fin 4 → ℝ) (hr : Antitone r) (hp : ∀ i, 0 ≤ r i)
    (T : Matrix (Fin 4) (Fin 3) ℂ) (ht : Tᴴ * T = 1) :
    ∃ (J : Matrix (Fin 4) (Fin 3) ℂ) (u : U 3) (b : Fin 3 → ℝ), Jᴴ * J = 1 ∧ Antitone b ∧
      (∀ k, r k.succ ≤ b k) ∧ D r * T = J * spec u b := by
  obtain ⟨J, u, b, hj, hb, bp, e⟩ := polar (D r * T)
  let H := D (fun i ↦ r i ^ 2); have hH : H.IsHermitian := diagH _
  let A := Tᴴ * H * T; have hA : A.IsHermitian := isHermitian_conjTranspose_mul_mul T hH
  have eq : A = spec u (fun i ↦ b i ^ 2) := by
    have gram := congrArg (fun X : Matrix (Fin 4) (Fin 3) ℂ ↦ Xᴴ * X) e
    simp only [conjTranspose_mul, (diagH r).eq, (specH u b).eq] at gram
    calc A = (Tᴴ * D r) * (D r * T) := by
           dsimp only [A, H]; rw [← diag_sq]; simp only [Matrix.mul_assoc]
         _ = _ := by
           rw [gram, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ J, hj, Matrix.one_mul, spec_sq]
  have ea := eig_spec hA u _ (fun i j hij ↦ pow_le_pow_left₀ (bp _) (hb hij) 2) eq
  have eh := eig_spec hH 1 _ (fun i j hij ↦ pow_le_pow_left₀ (hp _) (hr hij) 2)
    (show H = spec 1 (fun i ↦ r i ^ 2) by simp [H, spec])
  refine ⟨J, u, b, hj, hb, fun k ↦ ?_, e⟩; have le := compress hH T ht k
  change ev hH k.succ ≤ ev hA k at le; rw [ea, eh] at le; exact (sq_le_sq₀ (hp _) (bp _)).mp le

open scoped Matrix.Norms.L2Operator
private lemma diag_norm {n : ℕ} (r : Fin (n + 1) → ℝ) (hr : ∀ j, 0 ≤ r j)
    (hmax : ∀ j, r j ≤ r 0) : ‖D r‖ = r 0 := by
  rw [Matrix.l2_opNorm_diagonal]; apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (hr _)).2; intro j
    simpa [Real.norm_eq_abs, abs_of_nonneg (hr j)] using hmax j
  · have z := norm_le_pi_norm (f := fun j ↦ (r j : ℂ)) 0
    simpa [Real.norm_eq_abs, abs_of_nonneg (hr 0)] using z
private lemma diag_trace {n : ℕ} (r : Fin n → ℝ) (hr : ∀ j, 0 ≤ r j) :
    (D r).traceNorm = ∑ i, r i := by
  rw [PhyslibExt.QuantumInfo.TraceNormDuality.traceNorm_diagonal]
  simp [Real.norm_eq_abs, abs_of_nonneg, hr]
private lemma lr_norm {n} (u v : U n) (A : M n) : ‖u.val * A * v.valᴴ‖ = ‖A‖ := by
  change ‖u.val * A * (star v).val‖ = _
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
-- PhysLib's trace-norm lemmas use the classical identity matrix. Compare its entries
-- rather than depending on a particular decidable equality instance.
private lemma iso_trace_left {k m n} (J : Matrix (Fin k) (Fin m) ℂ) (h : Jᴴ * J = 1)
    (X : Matrix (Fin m) (Fin n) ℂ) : (J * X).traceNorm = X.traceNorm := by
  apply Matrix.traceNorm_isometry_left; unfold Matrix.Isometry; ext i j
  have e := congrFun₂ h i j; by_cases q:i = j <;> simpa [Matrix.one_apply, q] using e
private lemma iso_trace_right {k m n} (J : Matrix (Fin k) (Fin m) ℂ) (h : Jᴴ * J = 1)
    (X : Matrix (Fin n) (Fin m) ℂ) : (X * Jᴴ).traceNorm = X.traceNorm := by
  apply Matrix.traceNorm_isometry_right; unfold Matrix.Isometry; ext i j
  have e := congrFun₂ h i j; by_cases q:i = j <;> simpa [Matrix.one_apply, q] using e
private lemma lr_trace {n} (u v : U n) (A : M n) :
    (u.val * A * v.valᴴ).traceNorm = A.traceNorm := by
  rw [iso_trace_right _ (uleft v), iso_trace_left _ (uleft u)]

-- Squared transition amplitudes between the two eigenbases form a doubly stochastic matrix.
private lemma bistoch (w : U 3) : (of fun i j ↦ ‖w.val i j‖ ^ 2) ∈ doublyStochastic ℝ (Fin 3) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ ↦ sq_nonneg _, ?_, Matrix.unitaryGroup_row_norm w⟩
  intro i; have row := Matrix.unitaryGroup_row_norm (star w) i
  change ∑ j, ‖w.valᴴ j i‖ ^ 2 = 1 at row
  simpa only [conjTranspose_apply, norm_star, of_apply] using row
private lemma trace_lower (a b : Fin 3 → ℝ) (ha : Antitone a) (hb : Antitone b) (u v : U 3) :
    ∑ i, a i * b i.rev ≤ ((spec u a) * (spec v b)).trace.re := by
  let w : U 3 := star u * v; let C : Matrix (Fin 3) (Fin 3) ℝ := of fun i j ↦ ‖w.val i j‖ ^ 2
  have eq : (spec u a * spec v b).trace = (D a * w.val * D b * w.valᴴ).trace := by
    change ((u.val * D a * u.valᴴ) * (v.val * D b * v.valᴴ)).trace = _
    have wh : w.valᴴ = v.valᴴ * u.val := by
      change (u.valᴴ * v.val)ᴴ = _; rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [wh]; change _ = (D a * (u.valᴴ * v.val) * D b * (v.valᴴ * u.val)).trace
    simp only [Matrix.mul_assoc]; rw [trace_mul_comm u.val]; simp only [Matrix.mul_assoc]
  have re : (D a * w.val * D b * w.valᴴ).trace.re = a ⬝ᵥ (C *ᵥ b) := by
    simp only [Matrix.trace, diag_apply, Complex.re_sum, C, Matrix.mulVec, dotProduct,
      Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Matrix.mul_apply, Complex.re_sum]
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, conjTranspose_apply]
    apply Finset.sum_congr rfl; intro j _
    change ((a i : ℂ) * w.val i j * (b j : ℂ) * star (w.val i j)).re = _
    rw [show (a i : ℂ) * w.val i j * (b j : ℂ) * star (w.val i j) =
        (a i * b j : ℝ) * (w.val i j * (starRingEnd ℂ) (w.val i j)) by
          simp only [RCLike.star_def]; push_cast; ring,
      Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp only [Matrix.of_apply]; ring
  rw [eq, re]; obtain ⟨c, hc, hs, hC⟩ := exists_eq_sum_perm_of_mem_doublyStochastic (bistoch w)
  change ∑ σ, c σ • σ.permMatrix ℝ = C at hC
  let low := ∑ i, a i * b i.rev
  have bound (σ : Equiv.Perm (Fin 3)) : low ≤ a ⬝ᵥ (σ.permMatrix ℝ *ᵥ b) := by
    have anti : Antivary a (b ∘ Fin.rev) := ha.antivary (hb.comp Fin.rev_anti)
    have z := anti.sum_mul_le_sum_mul_comp_perm (σ := σ.trans Fin.revPerm)
    simpa [low, dotProduct, Matrix.permMatrix_mulVec, Function.comp_def] using z
  calc _ = (∑ σ, c σ) * low := by rw [hs, one_mul]
       _ ≤ ∑ σ, c σ * (a ⬝ᵥ (σ.permMatrix ℝ *ᵥ b)) := by
         rw [Finset.sum_mul]
         exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (bound i) (hc i)
       _ = _ := by
         rw [← hC]; simp [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul]

/-- Twice the largest singular value minus the sum of all singular values. -/
private abbrev excess (X : M 4) := 2 * ‖X‖ - X.traceNorm
private lemma tail_bound (r : Fin 4 → ℝ) (hr : Antitone r) (hp : ∀ i, 0 ≤ r i) (v : U 4) :
    excess (D r * v.val * D r) ≤ (r 0) ^ 2 - (r 2) ^ 2 - 2 * r 1 * r 3 := by
  let X := D r * v.val * D r
  obtain ⟨u, w, s, sp, sa, _, eq⟩ := Matrix.exists_unitaryGroup_rectangularDiagonal_antitone 4 4 X
  have ds : X = u.val * D s * w.valᴴ := by
    rw [eq, Matrix.star_eq_conjTranspose]; congr 2; ext i j; by_cases e:i = j
    · subst j; simp [D]
    · simp [D, e, show i.val ≠ j.val from fun z ↦ e (Fin.ext z)]
  let I := incl Fin.succ; let T := w.val * I
  have hi : Iᴴ * I = 1 := incl_iso _ (Fin.succ_injective _)
  have ht : Tᴴ * T = 1 := iso_mul (uleft w) hi
  have xr : X * T = (u.val * I) * D (s ∘ Fin.succ) := by
    rw [ds]; dsimp only [T]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc w.valᴴ w.val, uleft,
      Matrix.one_mul, Matrix.mul_assoc, diag_incl, ← Matrix.mul_assoc]
  have tail : (X * T).traceNorm = ∑ k : Fin 3, s k.succ := by
    rw [xr, iso_trace_left _ (iso_mul (uleft u) hi)]
    exact diag_trace (s ∘ Fin.succ) (fun k ↦ sp k.succ)
  -- No cancellation of a singular diagonal: both thin polar factors are genuine isometries.
  obtain ⟨J, ub, b, hJ, banti, blo, hb⟩ := lower_polar r hr hp T ht
  obtain ⟨K, ua, a, hK, aanti, alo, ha⟩ := lower_polar r hr hp (v.val * J) (iso_mul (uleft v) hJ)
  have prod : X * T = K * (spec ua a * spec ub b) := by
    calc X * T = (D r * v.val) * (D r * T) := Matrix.mul_assoc ..
         _ = (D r * (v.val * J)) * spec ub b := by rw [hb]; simp only [Matrix.mul_assoc]
         _ = _ := by rw [ha, Matrix.mul_assoc]
  have tr_le := (Matrix.traceNorm_eq_max_re_tr_U (spec ua a * spec ub b)).2
    (show (spec ua a * spec ub b).trace.re ∈ _ from ⟨1, by simp⟩)
  have sum_le := (trace_lower a b aanti banti ua ub).trans tr_le
  rw [← iso_trace_left _ hK, ← prod, tail] at sum_le
  have rhs : ∑ k : Fin 3, r k.succ * r k.rev.succ ≤ ∑ k : Fin 3, a k * b k.rev :=
    Finset.sum_le_sum fun k _ ↦
      mul_le_mul (alo k) (blo k.rev) (hp _) ((hp _).trans (alo k))
  have tsum := rhs.trans sum_le; simp only [Fin.sum_univ_three] at tsum
  change r 1 * r 3 + r 2 * r 2 + r 3 * r 1 ≤ s 1 + s 2 + s 3 at tsum
  have nx : ‖X‖ = s 0 := by rw [ds, lr_norm, diag_norm s sp (fun i ↦ sa (Fin.zero_le i))]
  have tr : X.traceNorm = ∑ i, s i := by rw [ds, lr_trace, diag_trace _ sp]
  have nr := diag_norm r hp (fun i ↦ hr (Fin.zero_le i))
  have op : ‖X‖ ≤ r 0 * r 0 := by
    calc _ ≤ ‖D r * v.val‖ * ‖D r‖ := norm_mul_le ..
         _ = _ := by rw [CStarRing.norm_mul_coe_unitary, nr]
  change 2 * ‖X‖ - X.traceNorm ≤ _; rw [tr, Fin.sum_univ_four, nx]; rw [nx] at op
  nlinarith only [tsum, op]


/-- The two-qubit computational basis, in lexicographic order. -/
private abbrev basis4 : Fin 4 ≃ Qubit × Qubit := (finProdFinEquiv (m := 2) (n := 2)).symm
/-- Spin-flip matrix in lexicographic coordinates. -/
private abbrev S : M 4 := (Qubit.Y.val ⊗ₖ Qubit.Y.val).submatrix basis4 basis4
private lemma spin_entries : S=!![0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0] := by
  have e0 : basis4 0 = (0, 0) := by decide
  have e1 : basis4 1 = (0, 1) := by decide
  have e2 : basis4 2 = (1, 0) := by decide
  have e3 : basis4 3 = (1, 1) := by decide
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [S, Matrix.submatrix_apply, e0, e1, e2, e3, Qubit.Y, kroneckerMap_apply, Complex.I_sq]
private lemma spin_unitary : S ∈ unitaryGroup (Fin 4) ℂ := by
  apply mem_unitaryGroup_iff'.2; change Sᴴ * S = 1; rw [spin_entries]; ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, conjTranspose_apply,
    Fin.sum_univ_four, Matrix.one_apply, Matrix.vecMul, dotProduct]
/-- Amplitude of each computational component of a Bell vector. -/
private def halfAmp : ℝ := Real.sqrt (1 / 2)
private lemma halfAmp_sq : (halfAmp : ℂ) * (halfAmp : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, show halfAmp * halfAmp = (1 / 2 : ℝ) from
    Real.mul_self_sqrt (by norm_num)]; norm_num
/-- A real change of basis: its columns are Ψ+, |11⟩, Ψ−, |00⟩. -/
private def bell : U 4 :=
  let B : M 4 := !![0, 0, 0, 1; (halfAmp : ℂ), 0, halfAmp, 0;
    (halfAmp : ℂ), 0, -(halfAmp : ℂ), 0; 0, 1, 0, 0]
  ⟨B, mem_unitaryGroup_iff'.2 (by
    change Bᴴ * B = 1; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [B, Matrix.mul_apply, Matrix.vecMul, dotProduct, conjTranspose_apply,
        Fin.sum_univ_four, Matrix.one_apply, halfAmp_sq, Complex.conj_ofReal])⟩
/-- Transposition preserves unitarity; on a complex eigenbasis this is not the adjoint. -/
private def trU (w : U 4) : U 4 := ⟨w.valᵀ, mem_unitaryGroup_iff'.2 (by
  have tr := congrArg Matrix.transpose (uright w)
  rw [transpose_mul, transpose_one] at tr; exact tr)⟩
private lemma leftRight (u v : U 4) (X : M 4) : excess (u.val * X * v.valᴴ) = excess X := by
  rw [excess, lr_norm, lr_trace]
private lemma spin_excess (w : U 4) (r : Fin 4 → ℝ) :
    excess ((spec w r)ᵀ * S * spec w r) = excess (D r * (w.valᵀ * S * w.val) * D r) := by
  let a := trU (star w)
  have e : (spec w r)ᵀ * S * spec w r = a.val * (D r * (w.valᵀ * S * w.val) * D r) * w.valᴴ := by
    dsimp only [spec]; rw [transpose_mul, transpose_mul, diagonal_transpose]
    change (w.valᴴ)ᵀ * (D r * w.valᵀ) * S * (w.val * D r * w.valᴴ) = _
    dsimp only [a, trU]; simp only [Matrix.mul_assoc]; rfl
  rw [e, leftRight]
/-- The spin form in the moving eigenbasis. -/
private def twist (w : U 4) : U 4 := trU w * ⟨S, spin_unitary⟩ * w
private lemma bell_twist : (twist bell).val =
    !![1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0; 0, -1, 0, 0] := by
  change bell.valᵀ * S * bell.val = _; rw [spin_entries]; ext i j
  fin_cases i <;> fin_cases j <;> norm_num [bell, Matrix.mul_apply, Matrix.vecMul,
    dotProduct, Fin.sum_univ_four, halfAmp_sq]
private lemma bell_value (r : Fin 4 → ℝ) (hr : Antitone r) (hp : ∀ i, 0 ≤ r i) :
    excess (D r * (twist bell).val * D r) = (r 0) ^ 2 - (r 2) ^ 2 - 2 * r 1 * r 3 := by
  let g : Fin 4 → ℝ := ![r 0 ^ 2, r 1 * r 3, r 2 ^ 2, r 1 * r 3]
  have e : D r * (twist bell).val * D r = D g * (twist bell).val := by
    rw [bell_twist]; ext i j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp [g]; all_goals ring
  -- The first entry is largest; the relative order of the other three is immaterial.
  have ng (i) : 0 ≤ g i := by fin_cases i <;> simp [g, sq_nonneg, mul_nonneg (hp 1) (hp 3)]
  have mx (i) : g i ≤ g 0 := by
    have step (j k : Fin 4) : r j * r k ≤ r 0 * r 0 :=
      mul_le_mul (hr (Fin.zero_le j)) (hr (Fin.zero_le k)) (hp k) (hp 0)
    fin_cases i <;> simp [g, pow_two, step]
  have ee : D g * (twist bell).val = (1 : U 4).val * D g * (star (twist bell)).valᴴ := by
    change D g * (twist bell).val = (1 : M 4) * D g * ((twist bell).valᴴ)ᴴ; simp
  rw [e, ee, leftRight, excess, diag_norm g ng mx, diag_trace g ng]
  simp [g, Fin.sum_univ_four]; ring

private lemma spec_root (ρ : MState (Fin 4)) (v : U 4) (l : Fin 4 → ℝ) (pos : ∀ i, 0 ≤ l i)
    (hs : ρ.m = spec v l) : ρ.M.sqrt.mat = spec v (Real.sqrt ∘ l) := by
  let r := Real.sqrt ∘ l
  have hp : (D r).PosSemidef := PosSemidef.diagonal (fun i ↦ by
    change (0 : ℂ) ≤ (Real.sqrt (l i) : ℂ); exact_mod_cast Real.sqrt_nonneg (l i))
  have sq : spec v r * spec v r = ρ.m := by
    rw [spec_sq, hs]; congr 2; funext i; exact Real.sq_sqrt (pos i)
  exact (CFC.sqrt_unique (HermitianMat.sqrt_sq ρ.nonneg)
    (HermitianMat.zero_le_iff.mp ρ.M.sqrt_nonneg).nonneg).symm.trans
    (CFC.sqrt_unique sq (hp.mul_mul_conjTranspose_same v.val).nonneg)
/-- Global two-qubit unitaries in computational coordinates. -/
private def coords (u : unitaryGroup (Qubit × Qubit) ℂ) : U 4 :=
  ⟨u.val.submatrix basis4 basis4, submatrix_equiv_mem_unitary.mpr u.2⟩
/-- Pull a unitary in the four coordinates back to the physical register. -/
private def phys (v : U 4) : unitaryGroup (Qubit × Qubit) ℂ :=
  ⟨v.val.submatrix basis4.symm basis4.symm, submatrix_equiv_mem_unitary.mpr v.2⟩
private lemma coords_phys (v : U 4) : coords (phys v) = v := by
  apply Subtype.ext; ext i j; simp [coords, phys]
private lemma basis_change (ρ : MState (Qubit × Qubit)) (u : unitaryGroup (Qubit × Qubit) ℂ) :
    ((ρ.uConj u).relabel basis4).m = (coords u).val * (ρ.relabel basis4).m * (coords u).valᴴ := by
  change (u.val * ρ.m * u.valᴴ).submatrix basis4 basis4 = _
  rw [← submatrix_mul_equiv _ _ basis4 basis4 basis4,
    ← submatrix_mul_equiv _ _ basis4 basis4 basis4]; rfl
private lemma moved_spec (ρ : MState (Qubit × Qubit)) (u : unitaryGroup (Qubit × Qubit) ℂ)
    (v : U 4) (l : Fin 4 → ℝ) (hs : (ρ.relabel basis4).m = spec v l) :
    ((ρ.uConj u).relabel basis4).m = spec (coords u * v) l := by
  rw [basis_change, hs]; change (coords u).val * (v.val * D l * v.valᴴ) * (coords u).valᴴ = _
  change _ = ((coords u).val * v.val) * D l * ((coords u).val * v.val)ᴴ
  rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- **Wootters concurrence formula for two qubits.** Put $R=\sqrt\rho$ in the computational basis
and $S=\sigma_y\otimes\sigma_y$. For the ordered singular values of $R^T S R$, this evaluates
$\max(0,s_1-s_2-s_3-s_4)$ as $\max(0,2\|R^T S R\|_{\rm op}-\|R^T S R\|_1)$.
No identification with a convex roof is assumed or proved here.

Source: F. Verstraete, K. Audenaert, T. De Bie and B. De Moor, *Maximally entangled mixed states
of two qubits*, Phys. Rev. A 64 (2001), 012316, [DOI](https://doi.org/10.1103/PhysRevA.64.012316),
read in [arXiv:quant-ph/0011110v3, (1)–(4), p. 1](https://arxiv.org/pdf/quant-ph/0011110v3#page=1).
They attribute (2) to Wootters [2] (not read) and describe the singular values using an
eigenbasis square-root factor. The positive-root, operator-norm form is defined here. -/
@[expose] public def woottersFormula (ρ : MState (Qubit × Qubit)) : ℝ :=
  let e := (finProdFinEquiv : Qubit × Qubit ≃ Fin 4).symm
  let R := (ρ.relabel e).M.sqrt.mat
  let S := (Qubit.Y.val ⊗ₖ Qubit.Y.val).submatrix e e
  let G := Rᵀ * S * R
  max 0 (2 * ‖G‖ - G.traceNorm)
private lemma orbit_score (ρ : MState (Qubit × Qubit)) (u : unitaryGroup (Qubit × Qubit) ℂ)
    (v : U 4) (l : Fin 4 → ℝ) (pos : ∀ i, 0 ≤ l i) (hs : (ρ.relabel basis4).m = spec v l) :
    woottersFormula (ρ.uConj u) =
      max 0 (excess (D (Real.sqrt ∘ l) * (twist (coords u * v)).val * D (Real.sqrt ∘ l))) := by
  let R := ((ρ.uConj u).relabel basis4).M.sqrt.mat; change max 0 (excess (Rᵀ * S * R)) = _
  have root := spec_root _ (coords u * v) l pos (moved_spec ρ u v l hs); change R = _ at root
  rw [root, spin_excess]; rfl
private lemma maximum_of_basis (ρ : MState (Qubit × Qubit)) (v : U 4) (l : Fin 4 → ℝ)
    (hl : Antitone l) (pos : ∀ i, 0 ≤ l i) (hs : (ρ.relabel basis4).m = spec v l) :
    IsGreatest (Set.range (fun u : unitaryGroup (Qubit × Qubit) ℂ ↦ woottersFormula (ρ.uConj u)))
      (max 0 (l 0 - l 2 - 2 * Real.sqrt (l 1 * l 3))) := by
  let r := Real.sqrt ∘ l; have hr : Antitone r := Real.sqrt_monotone.comp_antitone hl
  have hp (i) : 0 ≤ r i := Real.sqrt_nonneg _
  have rhs : (r 0) ^ 2 - (r 2) ^ 2 - 2 * r 1 * r 3 = l 0 - l 2 - 2 * Real.sqrt (l 1 * l 3) := by
    dsimp only [r, Function.comp_apply]
    rw [Real.sq_sqrt (pos _), Real.sq_sqrt (pos _), Real.sqrt_mul (pos 1)]; ring
  constructor
  · let u := phys (bell * star v); refine ⟨u, ?_⟩
    change woottersFormula (ρ.uConj u) = _; rw [orbit_score ρ u v l pos hs]
    have eq : coords u * v = bell := by
      rw [show coords u = bell * star v from coords_phys _, mul_assoc, Unitary.star_mul_self,
        mul_one]
    rw [eq, bell_value r hr hp, rhs]
  · rintro _ ⟨u, rfl⟩; change woottersFormula (ρ.uConj u) ≤ _
    rw [orbit_score ρ u v l pos hs, ← rhs]
    exact max_le_max_left 0 (tail_bound r hr hp _)

-- Put the columns of the spectral theorem in descending rather than index order. The
-- reordering does not require choosing distinguished eigenvectors within a repeated eigenspace.
private lemma ordered_basis {A : M 4} (h : A.IsHermitian) : ∃ v : U 4, A = spec v (ev h) := by
  let p := eigenIndex 4; let u := h.eigenvectorUnitary
  let W := u.val.submatrix id p
  have iso : Wᴴ * W = 1 := by
    ext i j; have e := congrFun₂ (uleft u) (p i) (p j)
    change (∑ k, star (u.val k (p i)) * u.val k (p j)) = (1 : M 4) i j
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, p.injective.eq_iff] using e
  refine ⟨⟨W, mem_unitaryGroup_iff'.2 iso⟩, ?_⟩
  have de : A = spec u h.eigenvalues := h.spectral_theorem
  refine de.trans ?_; rw [← order_eigs h]; ext i j
  change (∑ k, (u.val * D h.eigenvalues) i k * u.valᴴ k j)=
      ∑ k, (W * D (h.eigenvalues ∘ p)) i k * Wᴴ k j
  simp only [D, Matrix.mul_diagonal, conjTranspose_apply, Function.comp_apply]
  exact (Equiv.sum_comp p (fun k ↦ u.val i k * (h.eigenvalues k : ℂ) * star (u.val j k))).symm
private lemma spectral_nonneg (ρ : MState (Fin 4)) (i : Fin 4) : 0 ≤ ev ρ.Hermitian i := by
  rw [← order_eigs]; exact ρ.eigenvalue_nonneg _

/-- **A maximizing unitary from an ordered eigenbasis.** Write the two-qubit density matrix in
computational coordinates as $V\operatorname{diag}(\lambda)V^*$, with decreasing eigenvalues.
There is a global unitary taking the columns of $V$ to $(\Psi_+,|11\rangle,\Psi_-,|00\rangle)$,
where $\Psi_\pm=(|01\rangle\pm|10\rangle)/\sqrt2$. It attains the greatest Wootters concurrence
formula on the orbit: $\max(0,\lambda_1-\lambda_3-2\sqrt{\lambda_2\lambda_4})$ in one-based
notation. No uniqueness of the maximizing unitary is asserted.

Source: F. Verstraete, K. Audenaert, T. De Bie and B. De Moor, *Maximally entangled mixed states
of two qubits*, Phys. Rev. A 64 (2001), 012316, [DOI](https://doi.org/10.1103/PhysRevA.64.012316),
read in arXiv:quant-ph/0011110v3,
[Thm. 1 and (7)–(12), p. 2](https://arxiv.org/pdf/quant-ph/0011110v3#page=2)
and [(13)–(18), p. 3](https://arxiv.org/pdf/quant-ph/0011110v3#page=3). Their inequality (13)
is attributed there to Wang and Xi [10] (not read). -/
public theorem attaining_unitary_of_eigenbasis (ρ : MState (Qubit × Qubit))
    (v : unitaryGroup (Fin 4) ℂ) (l : Fin 4 → ℝ) (hl : Antitone l)
    (hs : (ρ.relabel (finProdFinEquiv (m := 2) (n := 2)).symm).m =
      v.val * diagonal (fun i ↦ (l i : ℂ)) * v.valᴴ) :
    let e := (finProdFinEquiv (m := 2) (n := 2)).symm
    let t := (Real.sqrt (1 / 2) : ℂ)
    ∃ u : unitaryGroup (Qubit × Qubit) ℂ,
      (u.val.submatrix e e) * v.val = !![0, 0, 0, 1; t, 0, t, 0; t, 0, -t, 0; 0, 1, 0, 0] ∧
      woottersFormula (ρ.uConj u) = max 0 (l 0 - l 2 - 2 * Real.sqrt (l 1 * l 3)) ∧
      IsGreatest (Set.range fun w : unitaryGroup (Qubit × Qubit) ℂ ↦ woottersFormula (ρ.uConj w))
        (woottersFormula (ρ.uConj u)) := by
  dsimp only; let σ := ρ.relabel basis4
  have evl : ev σ.Hermitian = l := eig_spec σ.Hermitian v l hl hs
  have hp (i) : 0 ≤ l i := evl ▸ spectral_nonneg σ i
  let u := phys (bell * star v)
  have bv : coords u * v = bell := by
    rw [show coords u = bell * star v from coords_phys _, mul_assoc, Unitary.star_mul_self, mul_one]
  have de : woottersFormula (ρ.uConj u) = max 0 (l 0 - l 2 - 2 * Real.sqrt (l 1 * l 3)) := by
    rw [orbit_score ρ u v l hp hs, bv, bell_value _ (Real.sqrt_monotone.comp_antitone hl)
      (fun _ ↦ Real.sqrt_nonneg _)]
    simp only [Function.comp_apply, Real.sq_sqrt (hp _), Real.sqrt_mul (hp 1), mul_assoc]
  refine ⟨u, ?_, de, ?_⟩
  · exact congrArg Subtype.val bv
  · rw [de]; exact maximum_of_basis ρ v l hl hp hs

/-- **Maximum Wootters concurrence formula on a two-qubit unitary orbit.** Let
$\lambda_1\ge\lambda_2\ge\lambda_3\ge\lambda_4$ be the eigenvalues of the state, counted with
multiplicity. Over all global unitary conjugations, the greatest value of the Wootters formula is
$\max(0,\lambda_1-\lambda_3-2\sqrt{\lambda_2\lambda_4})$. The maximum is attained, also for
singular states and when its value is zero. This is about the spectral formula, not an
independently formalized convex roof or entanglement-of-formation functional.

Source: Verstraete, Audenaert, De Bie and De Moor, Phys. Rev. A 64 (2001), 012316,
[DOI](https://doi.org/10.1103/PhysRevA.64.012316), read in arXiv:quant-ph/0011110v3,
[(1)–(4), p. 1](https://arxiv.org/pdf/quant-ph/0011110v3#page=1),
[Thm. 1 and (7)–(12), p. 2](https://arxiv.org/pdf/quant-ph/0011110v3#page=2), and
[(13)–(18), p. 3](https://arxiv.org/pdf/quant-ph/0011110v3#page=3). -/
public theorem maximum_woottersFormula (ρ : MState (Qubit × Qubit)) :
    let σ := ρ.relabel (finProdFinEquiv (m := 2) (n := 2)).symm
    let l := σ.Hermitian.eigenvalues₀ ∘ finCongr (Fintype.card_fin 4).symm
    IsGreatest (Set.range fun u : unitaryGroup (Qubit × Qubit) ℂ ↦ woottersFormula (ρ.uConj u))
      (max 0 (l 0 - l 2 - 2 * Real.sqrt (l 1 * l 3))) := by
  intro σ l; obtain ⟨v, hv⟩ := ordered_basis σ.Hermitian
  have e : l = ev σ.Hermitian := by
    rw [← order_eigs]; funext i
    simp only [l, Function.comp_apply, IsHermitian.eigenvalues, eigenIndex,
      Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [e]; exact maximum_of_basis ρ v _ (LinearMap.IsSymmetric.eigenvalues_antitone ..)
    (spectral_nonneg σ) hv

end PhyslibExt.QuantumInfo.OrbitConcurrence
