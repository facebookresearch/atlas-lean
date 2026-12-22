/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Channels.MatrixMap
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import PhyslibExt.QuantumInfo.TraceNormDuality
import QuantumInfo.ForMathlib.HermitianMat.Rpow

/-!
# The completely bounded trace norm from the Choi matrix

## i. Amplified inputs

The input to an amplification is an arbitrary matrix of trace norm at most one; it need not be
positive or Hermitian. In particular, the two vectors in a rank-one input may be different.

## ii. The two density matrices

Reshaping those vectors gives rectangular factors on either side of the output–input Choi matrix.
Their positive Gram square roots give the same trace norm. This does not require either Gram
matrix to be invertible or the auxiliary space to have a particular dimension.
-/

noncomputable section
open Matrix Set
open scoped Matrix MatrixOrder ComplexOrder Kronecker
open PhyslibExt.QuantumInfo.TraceNormDuality
namespace PhyslibExt.QuantumInfo.DiamondNormChoi

variable {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

/-- A rank-one input, with possibly different left and right unit vectors. -/
private abbrev outer (u v : ι → ℂ) := vecMulVec u (star v)
private lemma hs_dot (u : ι → ℂ) : star u ⬝ᵥ u = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro i _
  change (starRingEnd ℂ) _ * _ = _; rw [Complex.conj_mul']; push_cast; rfl
private lemma outer_one (u v : ι → ℂ) (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) :
    (outer u v).traceNorm = 1 := by
  classical
  have e : (outer u v)ᴴ * outer u v = outer v v := by
    rw [outer, conjTranspose_vecMulVec]; simp only [star_star]
    change vecMulVec v (star u) * vecMulVec u (star v) = _
    rw [vecMulVec_mul_vecMulVec, hu, one_smul]
  have p := PosSemidef.outer_self_conj v
  have sq : outer v v * outer v v = outer v v := by
    rw [outer, vecMulVec_mul_vecMulVec, hv, one_smul]
  rw [traceNorm, e, CFC.sqrt_unique sq p.nonneg, outer, trace_vecMulVec, dotProduct_comm, hv]; rfl

/-- The two coordinate inclusions into a common direct sum. -/
private def inlMat (ι κ : Type*) [DecidableEq ι] : Matrix (ι ⊕ κ) ι ℂ :=
  of fun p j ↦ p.elim (fun i ↦ (1 : Matrix ι ι ℂ) i j) (fun _ ↦ 0)
/-- The inclusion of the right summand. -/
private def inrMat (ι κ : Type*) [DecidableEq κ] : Matrix (ι ⊕ κ) κ ℂ :=
  of fun p j ↦ p.elim (fun _ ↦ 0) (fun i ↦ (1 : Matrix κ κ ℂ) i j)
private lemma tr_adjoint (M : Matrix ι κ ℂ) : Mᴴ.traceNorm = M.traceNorm := by
  classical
  let L := inlMat ι κ; let R := inrMat ι κ
  have hl : L.Isometry := by
    change Lᴴ * L = 1; ext i j
    simp [L, inlMat, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
      conjTranspose_apply, eq_comm]
  have hr : R.Isometry := by
    change Rᴴ * R = 1; ext i j
    simp [R, inrMat, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
      conjTranspose_apply, eq_comm]
  let Z := L * M * Rᴴ
  have e : Zᴴ = R * Mᴴ * Lᴴ := by simp [Z, conjTranspose_mul, Matrix.mul_assoc]
  calc Mᴴ.traceNorm = (R * Mᴴ * Lᴴ).traceNorm := by
         rw [traceNorm_isometry_right hl, traceNorm_isometry_left hr]
       _ = Z.traceNorm := by rw [← e, traceNorm_conjTranspose]
       _ = M.traceNorm := by rw [show Z = L * M * Rᴴ from rfl, traceNorm_isometry_right hr,
         traceNorm_isometry_left hl]

private lemma same_gram (L : Matrix ι κ ℂ) (R : Matrix μ κ ℂ) (h : Lᴴ * L = Rᴴ * R)
    (M : Matrix κ ν ℂ) : (L * M).traceNorm = (R * M).traceNorm := by
  have gram (A : Matrix ι κ ℂ) : (A * M)ᴴ * (A * M) = Mᴴ * ((Aᴴ * A) * M) := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have gram' : (R * M)ᴴ * (R * M) = Mᴴ * ((Rᴴ * R) * M) := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  unfold Matrix.traceNorm; rw [gram, gram', h]
private lemma same_sandwich (L R : Matrix κ ι ℂ) (S T : Matrix μ ι ℂ)
    (hL : Lᴴ * L = Sᴴ * S) (hR : Rᴴ * R = Tᴴ * T) (J : Matrix ι ι ℂ) :
    (L * J * Rᴴ).traceNorm = (S * J * Tᴴ).traceNorm := by
  calc _ = (S * J * Rᴴ).traceNorm := by simp only [Matrix.mul_assoc]; apply same_gram _ _ hL
       _ = (R * (S * J)ᴴ).traceNorm := by
         rw [← tr_adjoint (S * J * Rᴴ), conjTranspose_mul, conjTranspose_conjTranspose]
       _ = (T * (S * J)ᴴ).traceNorm := same_gram _ _ hR _
       _ = _ := by
         rw [← tr_adjoint (S * J * Tᴴ)]
         simp only [conjTranspose_mul, conjTranspose_conjTranspose]

private lemma sum_le {α : Type*} (t : Finset α) (f : α → Matrix ι ι ℂ) :
    (∑ i ∈ t, f i).traceNorm ≤ ∑ i ∈ t, (f i).traceNorm := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]; exact (traceNorm_add_le ..).trans (add_le_add le_rfl ih)

/-- Reduction of the trace-norm unit ball to outer products of two independent unit vectors. -/
private lemma rank_bound (F : MatrixMap ι κ ℂ) (s : ℝ)
    (hs : 0 ≤ s) (h : ∀ u v : ι → ℂ, star u ⬝ᵥ u = 1 → star v ⬝ᵥ v = 1 →
      (F (outer u v)).traceNorm ≤ s) (M : Matrix ι ι ℂ) (hM : M.traceNorm ≤ 1) :
    (F M).traceNorm ≤ s := by
  classical
  let d i := Real.sqrt ((posSemidef_conjTranspose_mul_self M).1.eigenvalues i)
  obtain ⟨U, V, svd⟩ := exists_svd_sqrt_eigenvalues M
  change M = U.val * diagonal (fun i ↦ (d i : ℂ)) * V.valᴴ at svd
  have iso (W : unitaryGroup ι ℂ) : W.val.Isometry :=
    ((mem_unitaryGroup_iff_isometry W.val).mp W.2).1
  have col (W : unitaryGroup ι ℂ) (i : ι) : star (W.val.col i) ⬝ᵥ W.val.col i = 1 :=
    (congrFun₂ (mem_unitaryGroup_iff'.mp W.2) i i).trans (Matrix.one_apply_eq ..)
  have mass : ∑ i, d i = M.traceNorm := by
    rw [svd, traceNorm_isometry_right (iso V), traceNorm_isometry_left (iso U), traceNorm_diagonal]
    simp [d, abs_of_nonneg (Real.sqrt_nonneg _)]
  have expand : M = ∑ i, (d i : ℂ) • outer (U.val.col i) (V.val.col i) := by
    rw [svd]; ext a b; simp [outer, Matrix.mul_apply, Matrix.sum_apply, diagonal_apply,
      vecMulVec_apply, mul_assoc, mul_left_comm, mul_comm]
  rw [expand, map_sum]; simp only [map_smul]; refine (sum_le _ _).trans ?_
  calc (∑ i, ((d i : ℂ) • F (outer (U.val.col i) (V.val.col i))).traceNorm) ≤ ∑ i, d i * s := by
         apply Finset.sum_le_sum; intro i _; rw [traceNorm_smul]
         have di : 0 ≤ d i := Real.sqrt_nonneg _
         simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg di]
         exact mul_le_mul_of_nonneg_left (h _ _ (col U i) (col V i)) di
       _ = M.traceNorm * s := by rw [← Finset.sum_mul, mass]
       _ ≤ s := by simpa using mul_le_mul_of_nonneg_right hM hs

/-- Reshape a vector in input–ancilla order to an ancilla-by-input matrix. -/
private abbrev reshape (u : ι × κ → ℂ) : Matrix κ ι ℂ := of fun a i ↦ u (i, a)
private lemma reshape_trace (u : ι × κ → ℂ) : ((reshape u)ᴴ * reshape u).trace = star u ⬝ᵥ u := by
  simp [Matrix.trace, Matrix.mul_apply, reshape, dotProduct, Fintype.sum_prod_type]
/-- Gram density of a unit vector; its row space need not have the input dimension. -/
private def density [DecidableEq ι] (u : ι × κ → ℂ) (hu : star u ⬝ᵥ u = 1) : MState ι :=
  ⟨⟨_, (posSemidef_conjTranspose_mul_self (reshape u)).1⟩,
    HermitianMat.zero_le_iff.mpr (posSemidef_conjTranspose_mul_self _), by
      change ((reshape u)ᴴ * reshape u).trace.re = 1; rw [reshape_trace, hu]; rfl⟩
/-- Apply a factor to the auxiliary indices of the Choi matrix. -/
private abbrev leftFactor (o : Type*) [DecidableEq o] (L : Matrix ι κ ℂ) :=
  (1 : Matrix o o ℂ) ⊗ₖ L
omit [Fintype ι] in
private lemma factor_gram [DecidableEq ν] (L : Matrix κ ι ℂ) (R : Matrix μ ι ℂ)
    (h : Lᴴ * L = Rᴴ * R) : (leftFactor ν L)ᴴ * leftFactor ν L =
    (leftFactor ν R)ᴴ * leftFactor ν R := by
  simp only [leftFactor, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, h]
private lemma root_gram [DecidableEq ι] (ρ : MState ι) : ρ.M.sqrt.matᴴ * ρ.M.sqrt.mat = ρ.m := by
  rw [ρ.M.sqrt.H.eq]; exact HermitianMat.sqrt_sq ρ.nonneg
private lemma vec_formula [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] (Φ : MatrixMap ι μ ℂ)
    (u v : ι × κ → ℂ) : (Φ.kron (MatrixMap.id κ ℂ)) (outer u v) =
    leftFactor μ (reshape u) * Φ.choi_matrix * (leftFactor μ (reshape v))ᴴ := by
  have left (y a z j) : (leftFactor μ (reshape u) * Φ.choi_matrix) (y, a) (z, j) =
      ∑ i, u (i, a) * Φ.choi_matrix (y, i) (z, j) := by
    simp [leftFactor, reshape, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply, ite_mul, Finset.sum_ite_irrel]
  have right (M : Matrix (μ × κ) (μ × ι) ℂ) (y a z b) :
      (M * (leftFactor μ (reshape v))ᴴ) (y, a) (z, b) = ∑ j, M (y, a) (z, j) * star (v (j, b)) := by
    simp [leftFactor, reshape, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply, conjTranspose_apply, ite_mul, apply_ite, Finset.sum_ite_irrel]
  ext ⟨y, a⟩ ⟨z, b⟩; rw [right]; simp_rw [left, Finset.sum_mul]; rw [Finset.sum_comm]
  rw [MatrixMap.kron_def]; simp [MatrixMap.id, Matrix.single, MatrixMap.choi_matrix, outer,
    vecMulVec_apply, ite_and, Finset.sum_ite_irrel, mul_assoc, mul_comm, mul_left_comm]
/-- Choi sandwich, using the unnormalized output–input Choi convention. -/
private abbrev sand [DecidableEq ι] [DecidableEq μ] (Φ : MatrixMap ι μ ℂ) (ρ σ : MState ι) :=
  leftFactor μ ρ.M.sqrt.mat * Φ.choi_matrix * (leftFactor μ σ.M.sqrt.mat)ᴴ
private lemma unit_value [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] (Φ : MatrixMap ι μ ℂ)
    (u v : ι × κ → ℂ) (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) :
    ((Φ.kron (MatrixMap.id κ ℂ)) (outer u v)).traceNorm =
      (sand Φ (density u hu) (density v hv)).traceNorm := by
  rw [vec_formula]; apply same_sandwich
  · apply factor_gram; exact (root_gram (density u hu)).symm
  · apply factor_gram; exact (root_gram (density v hv)).symm

private lemma cont_root {d : Type*} [Fintype d] [DecidableEq d] :
    Continuous (fun A : HermitianMat d ℂ ↦ A.sqrt) :=
  HermitianMat.cfc_continuous Real.continuous_sqrt
private lemma cont_traceNorm : Continuous (Matrix.traceNorm : Matrix ι ι ℂ → ℝ) := by
  classical
  let G (M : Matrix ι ι ℂ) : HermitianMat ι ℂ := ⟨Mᴴ * M, (posSemidef_conjTranspose_mul_self M).1⟩
  have cg : Continuous G := by
    change Continuous (fun M : Matrix ι ι ℂ ↦ (⟨Mᴴ * M, _⟩ : HermitianMat ι ℂ))
    apply Continuous.subtype_mk; fun_prop
  have eq (M : Matrix ι ι ℂ) : M.traceNorm = (G M).sqrt.trace := by
    have sq := HermitianMat.sqrt_sq (show 0 ≤ G M from HermitianMat.zero_le_iff.mpr
      (posSemidef_conjTranspose_mul_self M))
    have ps := HermitianMat.zero_le_iff.mp (G M).sqrt_nonneg
    change (G M).sqrt.mat * (G M).sqrt.mat = Mᴴ * M at sq
    rw [Matrix.traceNorm, CFC.sqrt_unique sq ps.nonneg, HermitianMat.trace_eq_re_trace]
  rw [funext eq]
  exact HermitianMat.continuous_trace.comp (cont_root.comp cg)
private lemma cont_sand [DecidableEq ι] [DecidableEq μ] (Φ : MatrixMap ι μ ℂ) :
    Continuous (fun p : MState ι × MState ι ↦ (sand Φ p.1 p.2).traceNorm) := by
  have cr : Continuous (fun ρ : MState ι ↦ ρ.M.sqrt.mat) :=
    HermitianMat.continuous_mat.comp (cont_root.comp MState.Continuous_HermitianMat)
  have cl : Continuous (fun ρ : MState ι ↦ leftFactor μ ρ.M.sqrt.mat) := by
    apply continuous_matrix; intro i j
    exact continuous_const.mul (cr.matrix_elem i.2 j.2)
  exact cont_traceNorm.comp (((cl.comp continuous_fst).mul continuous_const).mul
    (cl.comp continuous_snd).matrix_conjTranspose)

/-- Vectorization in input–reference order of the positive square root of a density matrix. -/
private def rootKet [DecidableEq ι] (ρ : MState ι) : Ket (ι × ι) where
  vec ij := ρ.M.sqrt.mat ij.2 ij.1
  normalized' := by
    let u : ι × ι → ℂ := fun p ↦ ρ.M.sqrt.mat p.2 p.1
    have e : (reshape u)ᴴ * reshape u = ρ.m := root_gram ρ
    have unit : star u ⬝ᵥ u = 1 := by rw [← reshape_trace, e, ρ.tr']
    exact_mod_cast (hs_dot u).symm.trans unit
private lemma root_unit [DecidableEq ι] (ρ : MState ι) :
    star (rootKet ρ).vec ⬝ᵥ (rootKet ρ).vec = 1 := by
  rw [hs_dot, (rootKet ρ).normalized']; norm_num

/-- **Completely bounded trace-norm optimization.** The attainable values are the output trace
norms of all finite amplifications, acting on arbitrary square inputs of trace norm at most one.
The input need not be Hermitian, and the complex-linear map need not preserve Hermiticity.

Source: J. Watrous, *Simpler semidefinite programs for completely bounded norms*, read in
[arXiv:1207.5726v2, p. 3, before (1) and in (2)](https://arxiv.org/pdf/1207.5726v2#page=3). -/
@[expose] public def amplifiedValues {n m : ℕ} (Φ : MatrixMap (Fin n) (Fin m) ℂ) : Set ℝ :=
  {t | ∃ k : ℕ, 0 < k ∧ ∃ W : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ,
    W.traceNorm ≤ 1 ∧ t = ((Φ.kron (MatrixMap.id (Fin k) ℂ)) W).traceNorm}

/-- **Two-sided Choi trace norms.** Use the output–input Choi matrix of the map, without
normalizing it by the input dimension. The two positive square roots on its input factors may
come from different density states.

Source: J. Watrous, *Simpler semidefinite programs for completely bounded norms*, read in
[arXiv:1207.5726v2, §3.1, (10) and Theorem 6, p. 10](https://arxiv.org/pdf/1207.5726v2#page=10).
-/
@[expose] public def choiValues {n m : ℕ} (Φ : MatrixMap (Fin n) (Fin m) ℂ) : Set ℝ :=
  {t | ∃ ρ σ : MState (Fin n), t = (((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ ρ.M.sqrt.mat) *
    Φ.choi_matrix * ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ σ.M.sqrt.mat)).traceNorm}

omit [Fintype μ] in
private lemma plain [DecidableEq μ] [DecidableEq ι] (a : MState ι) :
    (leftFactor μ a.M.sqrt.mat)ᴴ = leftFactor μ a.M.sqrt.mat := by
  simp only [leftFactor, conjTranspose_kronecker, conjTranspose_one, a.M.sqrt.H.eq]
private lemma compact_max_pair {D : Type*} [TopologicalSpace D] [CompactSpace D] [Nonempty D]
    {f : D × D → ℝ} (hf : Continuous f) : ∃ ρ σ : D, ∀ a b : D, f (a, b) ≤ f (ρ, σ) := by
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn (s := (Set.univ : Set (D × D)))
    (f := f) Set.univ_nonempty hf.continuousOn
  exact ⟨p.1, p.2, fun a b ↦ hp (Set.mem_univ (a, b))⟩
private lemma best_pair [Nonempty ι] [DecidableEq ι] [DecidableEq μ] (Φ : MatrixMap ι μ ℂ) :
    ∃ ρ σ : MState ι, ∀ a b : MState ι,
      (sand Φ a b).traceNorm ≤ (sand Φ ρ σ).traceNorm := by
  let : Nonempty (MState ι) := ⟨MState.uniform⟩
  exact compact_max_pair (f := fun p : MState ι × MState ι ↦ (sand Φ p.1 p.2).traceNorm)
    (cont_sand Φ)
private lemma amplify_bound [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] (Φ : MatrixMap ι μ ℂ)
    (ρ σ : MState ι) (best : ∀ a b, (sand Φ a b).traceNorm ≤ (sand Φ ρ σ).traceNorm)
    (W : Matrix (ι × κ) (ι × κ) ℂ) (hw : W.traceNorm ≤ 1) :
    ((Φ.kron (MatrixMap.id κ ℂ)) W).traceNorm ≤ (sand Φ ρ σ).traceNorm := by
  refine rank_bound (Φ.kron (MatrixMap.id κ ℂ)) _ (traceNorm_nonneg (sand Φ ρ σ)) ?_ W hw
  intro u v hu hv; rw [unit_value Φ u v hu hv]; exact best _ _
private lemma square_attain [DecidableEq ι] [DecidableEq μ] (Φ : MatrixMap ι μ ℂ)
    (ρ σ : MState ι) : (sand Φ ρ σ).traceNorm =
      ((Φ.kron (MatrixMap.id ι ℂ)) (outer (rootKet ρ).vec (rootKet σ).vec)).traceNorm := by
  rw [vec_formula]; rfl

/-- **Watrous's Choi formula for the diamond norm.** For every complex-linear map
$\Phi:M_n(\mathbb C)\to M_m(\mathbb C)$ with $n>0$, the trace norms of all finite amplifications
on the trace-norm unit ball and the two-density Choi trace norms have the same attained maximum.
A rank-one input $uv^*$ on an auxiliary space of input dimension attains it. In general this is
not a pure density matrix: $u$ and $v$ can differ.

Source: J. Watrous, *Simpler semidefinite programs for completely bounded norms*, read in
[arXiv:1207.5726v2, (2), p. 3](https://arxiv.org/pdf/1207.5726v2#page=3) and
[(10) and Theorem 6, p. 10](https://arxiv.org/pdf/1207.5726v2#page=10). Watrous states both
stabilization at the input dimension and the maximum over two input density matrices. -/
public theorem exists_common_maximum {n m : ℕ} [NeZero n]
    (Φ : MatrixMap (Fin n) (Fin m) ℂ) :
    ∃ t : ℝ, IsGreatest (amplifiedValues Φ) t ∧ IsGreatest (choiValues Φ) t ∧
      ∃ u v : Ket (Fin n × Fin n), t = ((Φ.kron (MatrixMap.id (Fin n) ℂ))
        (vecMulVec u.vec (star v.vec))).traceNorm := by
  obtain ⟨ρ, σ, best⟩ := best_pair Φ
  let t := (sand Φ ρ σ).traceNorm
  let u := rootKet ρ; let v := rootKet σ
  have eq := square_attain Φ ρ σ
  have am : t ∈ amplifiedValues Φ := by
    refine ⟨n, Nat.pos_of_ne_zero (NeZero.ne n), outer u.vec v.vec, ?_, eq⟩
    exact (outer_one _ _ (root_unit ρ) (root_unit σ)).le
  have cm : t ∈ choiValues Φ := by
    refine ⟨ρ, σ, ?_⟩
    change (sand Φ ρ σ).traceNorm = _
    rw [sand, plain σ]
  refine ⟨t, ⟨am, ?_⟩, ⟨cm, ?_⟩, u, v, eq⟩
  · rintro z ⟨k, _, W, hW, rfl⟩; exact amplify_bound Φ ρ σ best W hW
  · rintro z ⟨a, b, rfl⟩
    have h : (sand Φ a b).traceNorm ≤ t := best a b
    rw [sand, plain b] at h; exact h

end PhyslibExt.QuantumInfo.DiamondNormChoi
