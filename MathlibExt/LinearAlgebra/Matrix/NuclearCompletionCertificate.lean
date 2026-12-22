/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.LowRankRecovery
import MathlibExt.Analysis.InnerProductSpace.EckartYoungFrobenius
import MathlibExt.Analysis.InnerProductSpace.SchmidtExpansionRecognition
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic dual certificates for nuclear-norm matrix completion

The certificate is supported on the observed entries. Its tangent part equals the polar
factor of the reference matrix, and its normal part lies strictly inside the operator-norm
unit ball. The proof obtains a nuclear-norm supporting inequality from trace duality.
-/

open Matrix MathlibExt.LinearAlgebra.Matrix.LowRankRecovery

namespace Matrix.CompletionCertificate

variable {m n r : ℕ}

private abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
private noncomputable def op (A : Mat m n) : ℝ := ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖
private def pair (Y H : Mat m n) : ℝ := (Yᵀ * H).trace
private def IsoCols (U : Mat m r) : Prop := Uᵀ * U = 1
private noncomputable def base (U : Mat m r) (V : Mat n r) (s : Fin r → ℝ) : Mat m n :=
  U * diagonal s * Vᵀ

/-- **Normal component at the row and column spaces of a compact singular value decomposition.**

Given real matrices $U,V$ with orthonormal columns, put $P=UU^T$ and $Q=VV^T$. The component
of $H$ orthogonal to the fixed-rank tangent space is $N(H)=(I-P)H(I-Q)$. Thus $N(H)=0$
means $H$ is tangent, and $H-N(H)$ is the tangent component.

Source: E. J. Candès and B. Recht, *Exact Matrix Completion via Convex Optimization*,
Foundations of Computational Mathematics 9 (2009), no. 6, 717–772,
[DOI](https://doi.org/10.1007/s10208-009-9045-5), read in
[arXiv:0805.4471v1](https://arxiv.org/pdf/0805.4471v1#page=15), (3.5) and the following
display, p. 15.
The formula is defined for all real frames here; the projection interpretation uses orthonormal
columns. -/
@[expose] public noncomputable def normalPart (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (H : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (1 - U * Uᵀ) * H * (1 - V * Vᵀ)

section

variable {m n r : ℕ}

private theorem compl_mul_frame {U : Mat m r} (hU : IsoCols U) : (1 - U * Uᵀ) * U = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, show Uᵀ * U = 1 from hU,
    Matrix.mul_one, sub_self]

private theorem compl_idempotent {U : Mat m r} (hU : IsoCols U) :
    (1 - U * Uᵀ) * (1 - U * Uᵀ) = 1 - U * Uᵀ := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, compl_mul_frame hU,
    Matrix.zero_mul, sub_zero]

private theorem normal_normal {U : Mat m r} {V : Mat n r} (hU : IsoCols U) (hV : IsoCols V)
    (H : Mat m n) : normalPart U V (normalPart U V H) = normalPart U V H := by
  let P := 1 - U * Uᵀ
  let Q := 1 - V * Vᵀ
  change P * (P * H * Q) * Q = P * H * Q
  calc
    _ = (P * P) * H * (Q * Q) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [show P * P = P from compl_idempotent hU,
          show Q * Q = Q from compl_idempotent hV]

private theorem pair_normal (U : Mat m r) (V : Mat n r) (Z H : Mat m n) :
    pair (normalPart U V Z) H = pair Z (normalPart U V H) := by
  simp only [pair, normalPart, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_transpose]
  rw [Matrix.mul_assoc (1 - V * Vᵀ), Matrix.trace_mul_comm (1 - V * Vᵀ)]
  simp only [Matrix.mul_assoc]

private theorem normal_base {U : Mat m r} (V : Mat n r) (hU : IsoCols U) (s : Fin r → ℝ) :
    normalPart U V (base U V s) = 0 := by
  simp only [normalPart, base, ← Matrix.mul_assoc, compl_mul_frame hU, Matrix.zero_mul]

private theorem pair_base_eq_zero_of_normal_eq_self {U : Mat m r} {V : Mat n r} {W : Mat m n}
    (hU : IsoCols U) (hW : normalPart U V W = W) (s : Fin r → ℝ) : pair W (base U V s) = 0 := by
  rw [← hW, pair_normal, normal_base V hU]
  simp [pair]

private theorem normal_add_smul (U : Mat m r) (V : Mat n r) (W H : Mat m n) (t : ℝ) :
    normalPart U V (W + t • H) = normalPart U V W + t • normalPart U V H := by
  simp only [normalPart, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

private theorem pair_eq_sum_entries (Y H : Mat m n) :
    pair Y H = ∑ i, ∑ j, Y i j * H i j := by
  simpa only [pair, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    using (Finset.sum_comm (f := fun j i => Y i j * H i j) (s := Finset.univ) (t := Finset.univ))

private theorem pair_self_pos {A : Mat m n} (h : A ≠ 0) : 0 < pair A A := by
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! hall
    exact h (Matrix.ext fun i j => hall i j)
  rw [pair_eq_sum_entries]
  refine Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun l _ => mul_self_nonneg (A k l)) ?_
  exact ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun l _ => mul_self_nonneg (A i l))
    ⟨j, Finset.mem_univ j, mul_self_pos.mpr hij⟩⟩

private theorem pair_eq_zero_of_disjoint_support (Ω : Finset (Fin m × Fin n)) {Y H : Mat m n}
    (hY : ∀ i j, (i, j) ∉ Ω → Y i j = 0) (hH : ∀ i j, (i, j) ∈ Ω → H i j = 0) :
    pair Y H = 0 := by
  rw [pair_eq_sum_entries]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : (i, j) ∈ Ω
  · rw [hH i j hij, mul_zero]
  · rw [hY i j hij, zero_mul]

end

section

variable {m n r : ℕ}

local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "lin" => Matrix.toEuclideanLin

private lemma lin_mul_apply (A : Mat m n) (B : Mat n r) (x : E[r]) :
    lin (A * B) x = lin A (lin B x) := by
  simp [Matrix.toEuclideanLin]

private lemma inner_lin (A : Mat m r) (x : E[r]) (y : E[m]) :
    inner ℝ (lin A x) y = inner ℝ x (lin Aᵀ y) := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma lin_transpose_cancel (A : Mat m r) (hA : IsoCols A) (x : E[r]) :
    lin Aᵀ (lin A x) = x := by
  rw [← lin_mul_apply, (show Aᵀ * A = 1 from hA)]
  simp [Matrix.toEuclideanLin]

private lemma iso_norm_sq (A : Mat m r) (hA : IsoCols A) (x : E[r]) :
    ‖lin A x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_lin, lin_transpose_cancel A hA,
    real_inner_self_eq_norm_sq]

/- A normal contraction can be added to the sign matrix without exceeding unit operator norm. -/
private theorem op_sign_add (U : Mat m r) (V : Mat n r) (W : Mat m n)
    (hU : IsoCols U) (hV : IsoCols V) (hW : normalPart U V W = W) (hn : op W ≤ 1) :
    op (U * Vᵀ + W) ≤ 1 := by
  have hu : Uᵀ * (1 - U * Uᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, (show Uᵀ * U = 1 from hU),
      Matrix.one_mul, sub_self]
  have hv : (1 - V * Vᵀ) * V = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, (show Vᵀ * V = 1 from hV),
      Matrix.mul_one, sub_self]
  have hUW : Uᵀ * W = 0 := calc
    Uᵀ * W = Uᵀ * normalPart U V W := congrArg (Uᵀ * ·) hW.symm
    _ = 0 := by simp [normalPart, ← Matrix.mul_assoc, hu]
  have hWV : W * V = 0 := calc
    W * V = normalPart U V W * V := congrArg (· * V) hW.symm
    _ = 0 := by simp [normalPart, Matrix.mul_assoc, hv]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  let a := lin Vᵀ x
  let z := x - lin V a
  have hx : lin V a + z = x := by dsimp only [z]; abel
  have hVz : inner ℝ (lin V a) z = 0 := by
    rw [inner_lin]
    simp [z, lin_transpose_cancel V hV, a]
  have hWz : lin W z = lin W x := by
    simp [z, ← lin_mul_apply, hWV]
  have horth : inner ℝ (lin U a) (lin W z) = 0 := by
    rw [inner_lin, ← lin_mul_apply, hUW]
    simp
  have hbound : ‖lin W z‖ ≤ ‖z‖ := by
    simpa only [LinearMap.coe_toContinuousLinearMap', one_mul] using
      (lin W).toContinuousLinearMap.le_of_opNorm_le hn z
  have hin : ‖x‖ ^ 2 = ‖a‖ ^ 2 + ‖z‖ ^ 2 := calc
    ‖x‖ ^ 2 = ‖lin V a + z‖ ^ 2 := congrArg (fun t => ‖t‖ ^ 2) hx.symm
    _ = _ := by rw [norm_add_sq_real, hVz, iso_norm_sq V hV]; ring
  rw [one_mul]
  change ‖lin (U * Vᵀ + W) x‖ ≤ ‖x‖
  rw [map_add, LinearMap.add_apply, lin_mul_apply, ← hWz]
  change ‖lin U a + lin W z‖ ≤ ‖x‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq_real, horth, iso_norm_sq U hU, hin, mul_zero, add_zero]
  gcongr


end

section

variable {m n r : ℕ}

private theorem pair_base_eq_sum (Z : Mat m n) (U : Mat m r) (V : Mat n r)
    (s : Fin r → ℝ) :
    pair Z (base U V s) = ∑ i, ((Z * V)ᵀ * U) i i * s i := by
  rw [pair, base, Matrix.trace_mul_cycle', ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.transpose_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]

private theorem sign_trace_base (U : Mat m r) (V : Mat n r) (s : Fin r → ℝ)
    (hU : IsoCols U) (hV : IsoCols V) : pair (U * Vᵀ) (base U V s) = ∑ i, s i := by
  rw [pair_base_eq_sum, Matrix.mul_assoc U, show Vᵀ * V = 1 from hV, Matrix.mul_one,
    show Uᵀ * U = 1 from hU]
  simp

end

section

variable {m n : ℕ}

private theorem op_nonneg (A : Mat m n) : 0 ≤ op A := norm_nonneg _

private theorem op_add_le (A B : Mat m n) : op (A + B) ≤ op A + op B := by
  simp only [op, map_add]
  exact norm_add_le _ _

private theorem op_smul (t : ℝ) (A : Mat m n) : op (t • A) = |t| * op A := by
  simp only [op, map_smul, norm_smul, Real.norm_eq_abs]

/- A matrix strictly inside the operator-norm unit ball admits a positive step in any direction. -/
private theorem exists_small_step (W N : Mat m n) (hw : op W < 1) :
    ∃ t : ℝ, 0 < t ∧ op (W + t • N) ≤ 1 := by
  let t := (1 - op W) / (1 + op N)
  have hden : 0 < 1 + op N := add_pos_of_pos_of_nonneg zero_lt_one (op_nonneg N)
  have ht : 0 < t := div_pos (sub_pos.mpr hw) hden
  have hslack : t * (1 + op N) = 1 - op W := div_mul_cancel₀ _ hden.ne'
  refine ⟨t, ht, (op_add_le W (t • N)).trans ?_⟩
  rw [op_smul, abs_of_pos ht]
  rw [mul_add, mul_one] at hslack
  linarith only [hslack, ht]

end

section

variable {m n r : ℕ}

private theorem tracePair_add_fst (A B H : Mat m n) : pair (A + B) H = pair A H + pair B H := by
  simp only [pair, transpose_add, Matrix.add_mul, trace_add]

private theorem tracePair_smul_fst (t : ℝ) (A H : Mat m n) : pair (t • A) H = t * pair A H := by
  simp only [pair, transpose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]

private theorem strict_completion_of_step (U : Mat m r) (V : Mat n r) (s : Fin r → ℝ)
    (Y H : Mat m n) (hT : Y - normalPart U V Y = U * Vᵀ) (hY : pair Y H = 0)
    (hpos : 0 < pair (normalPart U V H) H) (t : ℝ) (ht : 0 < t)
    (hsub : nuclearNorm (base U V s) + pair (U * Vᵀ + (normalPart U V Y + t • normalPart U V H)) H ≤
      nuclearNorm (base U V s + H)) : nuclearNorm (base U V s) < nuclearNorm (base U V s + H) := by
  have hdecomp : U * Vᵀ + (normalPart U V Y + t • normalPart U V H) = Y + t • normalPart U V H := by
    rw [← hT]
    abel
  rw [hdecomp, tracePair_add_fst, tracePair_smul_fst, hY, zero_add] at hsub
  linarith only [hsub, mul_pos ht hpos]

end

section

open Finset

/- For nonnegative families, the multiplicities of positive values determine the sum. -/
private theorem sum_eq_of_positive_counts {r n : ℕ} (s : Fin r → ℝ) (v : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hv : ∀ j, 0 ≤ v j)
    (hc : ∀ t : ℝ, 0 < t →
      (Finset.univ.filter fun i : Fin r ↦ s i = t).card =
        (Finset.univ.filter fun j : Fin n ↦ v j = t).card) :
    ∑ i, s i = ∑ j, v j := by
  classical
  let values := Finset.univ.image s ∪ Finset.univ.image v
  have hsm (i : Fin r) (_ : i ∈ Finset.univ) : s i ∈ values :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem s (Finset.mem_univ i))
  have hvm (j : Fin n) (_ : j ∈ Finset.univ) : v j ∈ values :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ j))
  refine (Finset.sum_fiberwise_of_maps_to' hsm (fun t ↦ t)).symm.trans ?_
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to' hvm (fun t ↦ t))
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  by_cases hzero : t = 0
  · simp [hzero]
  have hnonneg : 0 ≤ t := by
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact hs i
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
      exact hv j
  simp only [Finset.sum_const, hc t (lt_of_le_of_ne hnonneg (Ne.symm hzero))]

/- The domain dimension bounds the support of the singular values, so `Fin n` suffices. -/
private theorem nuclearNorm_eq_sum_fin {m n : ℕ} (A : Mat m n) :
    nuclearNorm A = ∑ i : Fin n, (Matrix.toEuclideanLin A).singularValues i.val := by
  let T := Matrix.toEuclideanLin A
  change T.singularValues.sum (fun _ x ↦ x) = ∑ i : Fin n, T.singularValues i.val
  rw [Finsupp.sum, Fin.sum_univ_eq_sum_range]
  apply Finset.sum_subset _ (fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi)
  intro i hi
  apply Finset.mem_range.mpr
  by_contra! h
  exact (Finsupp.mem_support_iff.mp hi) (T.singularValues_of_finrank_le
    (by simpa only [finrank_euclideanSpace_fin] using h))

end

section

open Finset

variable {m n r : ℕ}

private def euclideanCol (U : Mat m r) (i : Fin r) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun a ↦ U a i

private lemma inner_euclideanCol (U : Mat m r) (i : Fin r) (x : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (euclideanCol U i) x = (Uᵀ *ᵥ x.ofLp) i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp [euclideanCol, Matrix.mulVec, dotProduct]

private lemma orthonormal_euclideanCol (U : Mat m r) (hU : IsoCols U) :
    Orthonormal ℝ (euclideanCol U) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_euclideanCol]
  change (Uᵀ * U) i j = _
  rw [show Uᵀ * U = 1 from hU, Matrix.one_apply]

private lemma compact_schmidt_expansion (U : Mat m r) (V : Mat n r) (s : Fin r → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    toEuclideanLin (base U V s) x =
      ∑ i, (s i * inner ℝ (euclideanCol V i) x) • euclideanCol U i := by
  ext a
  change ((U * diagonal s * Vᵀ) *ᵥ x.ofLp) a =
    (∑ i, (s i * inner ℝ (euclideanCol V i) x) • euclideanCol U i).ofLp a
  rw [← mulVec_mulVec, ← mulVec_mulVec, WithLp.ofLp_sum, Finset.sum_apply]
  change (∑ i, U a i * (diagonal s *ᵥ (Vᵀ *ᵥ x.ofLp)) i) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal, inner_euclideanCol, mul_comm]
  rfl

/- Every positive coefficient in the compact factorization occurs with its full
multiplicity among the singular values, and there are no other positive singular values. -/
private theorem compact_positive_spectrum_counts (U : Mat m r) (V : Mat n r) (s : Fin r → ℝ)
    (hU : IsoCols U) (hV : IsoCols V) (hs : ∀ i, 0 ≤ s i) (t : ℝ) (ht : 0 < t) :
    (univ.filter fun i : Fin r ↦ s i = t).card =
      (univ.filter fun j : Fin n ↦ (toEuclideanLin (base U V s)).singularValues j = t).card := by
  classical
  let P := {i : Fin r // 0 < s i}
  have hT (x : EuclideanSpace ℝ (Fin n)) : toEuclideanLin (base U V s) x =
      ∑ i : P, (s i.val * inner ℝ (euclideanCol V i.val) x) • euclideanCol U i.val := by
    rw [compact_schmidt_expansion]
    apply Finset.sum_congr_set {i | 0 < s i} _ _ (fun _ _ ↦ rfl)
    intro i hi
    have hzero : s i = 0 := le_antisymm (le_of_not_gt hi) (hs i)
    simp [hzero]
  let L := toEuclideanLin (base U V s)
  have h := (L.hasEigenvector_and_card_singularValues_of_schmidt_expansion
    (s := fun i : P ↦ s i.val) (fun i ↦ i.property)
    ((orthonormal_euclideanCol V hV).comp (fun i : P ↦ i.val) Subtype.val_injective)
    ((orthonormal_euclideanCol U hU).comp (fun i : P ↦ i.val) Subtype.val_injective) hT).2 t ht
  have hcard : (univ.filter fun i : P ↦ s i.val = t).card =
      (univ.filter fun i : Fin r ↦ s i = t).card := by
    apply Finset.card_bij (fun i _ ↦ i.val)
    · intro i hi
      simpa using hi
    · intro i _ j _ hij
      exact Subtype.ext hij
    · intro i hi
      have hit : s i = t := (mem_filter.mp hi).2
      exact ⟨⟨i, hit ▸ ht⟩, by simpa using hit, rfl⟩
  exact hcard.symm.trans (h.trans (congrArg (fun k : ℕ ↦
    (univ.filter fun j : Fin k ↦ (toEuclideanLin (base U V s)).singularValues j = t).card)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))))

end

section

open Finset

variable {m n : ℕ}

/- A contraction paired with a matrix has trace at most the sum of its singular values. -/
private theorem public_trace_upper (Z A : Mat m n) (hz : op Z ≤ 1) : pair Z A ≤ nuclearNorm A := by
  classical
  let T := A.toEuclideanLin
  let S := Z.toEuclideanLin
  let b := EckartYoungFrobenius.rightSingularBasis A
  have image_norm (i : Fin n) : ‖T (b i)‖ = T.singularValues i := by
    have eig : (T.adjoint ∘ₗ T) (b i) = T.singularValues i ^ 2 • b i := by
      rw [T.sq_singularValues_fin finrank_euclideanSpace_fin]
      exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis finrank_euclideanSpace_fin i
    apply (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg i)).mp
    calc
      ‖T (b i)‖ ^ 2 = inner ℝ (b i) ((T.adjoint ∘ₗ T) (b i)) := by
        rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
      _ = T.singularValues i ^ 2 := by simp [eig, inner_smul_right]
  have ht : pair Z A = LinearMap.trace ℝ _ (S.adjoint ∘ₗ T) := by
    have hstar : Zᵀ.toEuclideanLin = S.adjoint := Z.toEuclideanLin_conjTranspose_eq_adjoint
    rw [← hstar, ← Matrix.toLpLin_mul_same]
    exact ((Zᵀ * A).trace_toLin_eq (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).symm
  calc
    pair Z A = ∑ i, inner ℝ (S (b i)) (T (b i)) := by
      rw [ht, LinearMap.trace_eq_sum_inner _ b]
      simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    _ ≤ ∑ i : Fin n, T.singularValues i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hunit : ‖S (b i)‖ ≤ 1 := by
        calc
          ‖S (b i)‖ ≤ op Z * ‖b i‖ := S.toContinuousLinearMap.le_opNorm _
          _ ≤ 1 := by simpa only [b.norm_eq_one, mul_one] using hz
      calc
        inner ℝ (S (b i)) (T (b i)) ≤ ‖S (b i)‖ * ‖T (b i)‖ := real_inner_le_norm _ _
        _ ≤ 1 * ‖T (b i)‖ := mul_le_mul_of_nonneg_right hunit (norm_nonneg _)
        _ = T.singularValues i := by rw [one_mul, image_norm]
    _ = nuclearNorm A := (nuclearNorm_eq_sum_fin A).symm

end

private theorem compact_nuclear_value (U : Mat m r) (V : Mat n r) (s : Fin r → ℝ)
    (hU : IsoCols U) (hV : IsoCols V) (hs : ∀ i, 0 ≤ s i) :
    nuclearNorm (base U V s) = ∑ i, s i := by
  rw [nuclearNorm_eq_sum_fin]
  exact (sum_eq_of_positive_counts s _ hs
    (fun i ↦ (Matrix.toEuclideanLin (base U V s)).singularValues_nonneg i)
    (compact_positive_spectrum_counts U V s hU hV hs)).symm

private theorem subgradient (U : Mat m r) (V : Mat n r) (s : Fin r → ℝ)
    (hU : IsoCols U) (hV : IsoCols V) (hs : ∀ i, 0 ≤ s i) (W H : Mat m n)
    (hW : normalPart U V W = W) (hOp : op W ≤ 1) :
    nuclearNorm (base U V s) + pair (U * Vᵀ + W) H ≤ nuclearNorm (base U V s + H) := by
  have h := public_trace_upper (U * Vᵀ + W) (base U V s + H)
    (op_sign_add U V W hU hV hW hOp)
  change ((U * Vᵀ + W)ᵀ * (base U V s + H)).trace ≤ _ at h
  rw [Matrix.mul_add, Matrix.trace_add] at h
  change pair (U * Vᵀ + W) (base U V s) + pair (U * Vᵀ + W) H ≤ _ at h
  rw [tracePair_add_fst, pair_base_eq_zero_of_normal_eq_self hU hW s, add_zero,
    sign_trace_base U V s hU hV, ← compact_nuclear_value U V s hU hV hs] at h
  exact h

/-- **A nuclear-norm supporting inequality at a compact real singular value decomposition.**

Let $X_0=U\Sigma V^T$ where $U,V$ have orthonormal columns and $\Sigma$ is diagonal with
nonnegative entries. If $W=(I-UU^T)W(I-VV^T)$ and $W$ has Euclidean operator norm at most
one, then for every perturbation $H$ the nuclear norm of $X_0+H$ is at least
$\|X_0\|_*+\operatorname{tr}((UV^T+W)^TH)$.

Source: E. J. Candès and B. Recht, *Exact Matrix Completion via Convex Optimization*,
Foundations of Computational Mathematics 9 (2009), no. 6, 717–772,
[DOI](https://doi.org/10.1007/s10208-009-9045-5), read in
[arXiv:0805.4471v1, (3.2)–(3.5), p. 15](https://arxiv.org/pdf/0805.4471v1#page=15).
The paper recalls the subgradient characterization, citing [23, 36], not consulted here.
The sufficient inequality, also allowing zero diagonal weights, is proved here. -/
public theorem nuclearNorm_supporting_bound (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hs : ∀ i, 0 ≤ s i)
    (W H : Matrix (Fin m) (Fin n) ℝ) (hW : normalPart U V W = W)
    (hOp : ‖(Matrix.toEuclideanLin W).toContinuousLinearMap‖ ≤ 1) :
    let X₀ := U * diagonal s * Vᵀ
    nuclearNorm X₀ + ((U * Vᵀ + W)ᵀ * H).trace ≤ nuclearNorm (X₀ + H) :=
  subgradient U V s hU hV hs W H hW hOp

/-- **A strict dual certificate gives the unique minimum-nuclear-norm completion.**

Let $X_0=U\Sigma V^T$ be a compact SVD of a real matrix, and let $\Omega$ be its observed
positions. Write $N(H)=(I-UU^T)H(I-VV^T)$ for the normal component. Assume that a tangent
matrix ($N(H)=0$) vanishing on $\Omega$ must be zero. Suppose that $Y$ vanishes off
$\Omega$, $Y-N(Y)=UV^T$, and $N(Y)$ has Euclidean operator norm strictly less than one.
Then every other matrix agreeing with $X_0$ on $\Omega$ has strictly larger nuclear norm.
The competing matrix has no rank constraint.

Source: E. J. Candès and B. Recht, *Exact Matrix Completion via Convex Optimization*,
Foundations of Computational Mathematics 9 (2009), no. 6, 717–772,
[DOI](https://doi.org/10.1007/s10208-009-9045-5), read in
[arXiv:0805.4471v1, Lemma 3.1 and (3.6), p. 16](https://arxiv.org/pdf/0805.4471v1#page=16).
This is the deterministic certificate for real entry sampling, not the probabilistic recovery
theorem. Support on the observed entries is the sampled-adjoint condition in the source. The
rank-zero and empty-dimension cases are proved here. -/
public theorem nuclearNorm_lt_of_completion_certificate (Ω : Finset (Fin m × Fin n))
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hs : ∀ i, 0 < s i)
    (X₀ : Matrix (Fin m) (Fin n) ℝ) (hX₀ : X₀ = U * diagonal s * Vᵀ)
    (hinj : ∀ H : Matrix (Fin m) (Fin n) ℝ, normalPart U V H = 0 →
      (∀ i j, (i, j) ∈ Ω → H i j = 0) → H = 0)
    (Y : Matrix (Fin m) (Fin n) ℝ) (hsupp : ∀ i j, (i, j) ∉ Ω → Y i j = 0)
    (htan : Y - normalPart U V Y = U * Vᵀ)
    (hstrict : ‖(Matrix.toEuclideanLin (normalPart U V Y)).toContinuousLinearMap‖ < 1)
    (X : Matrix (Fin m) (Fin n) ℝ) (hobs : ∀ i j, (i, j) ∈ Ω → X i j = X₀ i j)
    (hne : X ≠ X₀) : nuclearNorm X₀ < nuclearNorm X := by
  let H := X - X₀
  have hzero : ∀ i j, (i, j) ∈ Ω → H i j = 0 := fun i j hij ↦ sub_eq_zero.mpr (hobs i j hij)
  have hn : normalPart U V H ≠ 0 := fun h ↦ hne (sub_eq_zero.mp (hinj H h hzero))
  have hid := normal_normal hU hV H
  have he : pair (normalPart U V H) H = pair (normalPart U V H) (normalPart U V H) :=
    (congrArg (fun Z ↦ pair Z H) hid).symm.trans (pair_normal U V (normalPart U V H) H)
  obtain ⟨t, ht, hstep⟩ := exists_small_step (normalPart U V Y) (normalPart U V H) hstrict
  let W := normalPart U V Y + t • normalPart U V H
  have hw : normalPart U V W = W := by
    dsimp only [W]
    rw [normal_add_smul, normal_normal hU hV, hid]
  have hb := subgradient U V s hU hV (fun i ↦ (hs i).le) W H hw hstep
  have less := strict_completion_of_step U V s Y H htan
    (pair_eq_zero_of_disjoint_support Ω hsupp hzero) (he.symm ▸ pair_self_pos hn) t ht hb
  have hx : base U V s = X₀ := hX₀.symm
  simpa only [hx, H, add_sub_cancel] using less

end Matrix.CompletionCertificate
