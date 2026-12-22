/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.ChannelRepresentations
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# A bound on the mixed-unitary rank

## i. Overview

Carathéodory's theorem selects affinely independent unitary channels from a given decomposition.
In coordinates on the support of the Choi matrix, their differences belong to a complex kernel
of dimension $r^2-s$. Real independence suffices because the differences are Hermitian.

## ii. Main result

`exists_subdecomposition_of_choi_rank` retains unitaries from any given finite decomposition.
`IsMixedUnitary.exists_decomposition_of_choi_rank` gives the resulting bound for a channel.
-/

namespace PhyslibExt.QuantumInfo.Channels

open Matrix Set Module
open scoped Matrix ComplexOrder

/-- **Mixed-unitary channel.** A channel on one matrix algebra is mixed unitary if it is a
finite convex combination of unitary conjugations. Zero probabilities are allowed.

Source: M. Girard et al., *On the mixed-unitary rank of quantum channels*, Commun. Math. Phys.
394 (2022), no. 2, 919–951, [DOI](https://doi.org/10.1007/s00220-022-04412-y), read in
[arXiv:2003.14405v1, p. 2, Eqs. (4)–(5)](https://arxiv.org/pdf/2003.14405v1#page=2). The
empty matrix size is allowed here.
-/
@[expose] public def IsMixedUnitary {α : Type*} [Fintype α] [DecidableEq α]
    (Φ : CPTPMap α α) : Prop :=
  ∃ (N : ℕ) (p : Fin N → ℝ) (U : Fin N → unitaryGroup α ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∑ i, p i • (CPTPMap.ofUnitary (U i)).map = Φ.map

namespace MixedRank

/-- Square complex matrices on the given index type. -/
private abbrev M (ι : Type*) := Matrix ι ι ℂ
/-- Coefficient matrices indexed by ordered pairs, in the form used by linear combinations. -/
private abbrev C (κ : Type*) := κ × κ → ℂ
/-- Entries of an operator in the output–input order of Physlib's Choi matrix. -/
private def flat {α : Type*} (A : M α) (p : α × α) := A p.1 p.2
/-- The matrix with the flattened Kraus operators as its columns. -/
private def V {α κ : Type*} (K : κ → M α) : Matrix (α × α) κ ℂ := of fun p i ↦ flat (K i) p
/-- The positive outer product of a vector with itself; no normalization is assumed. -/
private def proj {α : Type*} (u : α → ℂ) := vecMulVec u (star u)
/-- The coefficients in the expansion of the adjoint of a Kraus combination times itself. -/
private def coeff {κ : Type*} (c : κ → ℂ) : C κ := fun p ↦ star (c p.1) * c p.2
/-- Combine the Kraus products with the entries of a coefficient matrix. -/
private abbrev prodMap {α κ : Type*} [Fintype κ] [Fintype α] (K : κ → M α) :=
  Fintype.linearCombination ℂ (fun p : κ × κ ↦ (K p.1)ᴴ * K p.2)
/-- Combine outer products of vectorized Kraus operators in Choi coordinates. -/
private abbrev outMap {α κ : Type*} [Fintype κ] (K : κ → M α) :=
  Fintype.linearCombination ℂ (fun p : κ × κ ↦ vecMulVec (flat (K p.2)) (star (flat (K p.1))))

private lemma real_indep {κ σ : Type*} [Finite σ] (X : σ → C κ)
    (herm : ∀ i j k, star (X i (k, j)) = X i (j, k)) (li : LinearIndependent ℝ X) :
    LinearIndependent ℂ X := by
  classical
  let := Fintype.ofFinite σ
  have real_zero (c : σ → ℂ) (hc : ∑ i, c i • X i = 0) : ∀ i, (c i).re = 0 := by
    apply Fintype.linearIndependent_iff.mp li
    funext ⟨j, k⟩
    have entry (j k : κ) : ∑ i, c i * X i (j, k) = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply] using congrFun hc (j, k)
    have adj := congrArg star (entry k j)
    simp only [star_sum, star_mul', herm, star_zero] at adj
    have add := congrArg₂ (· + ·) (entry j k) adj
    rw [← Finset.sum_add_distrib, add_zero] at add
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    have sum : (∑ i, ((c i).re : ℂ) * X i (j, k)) + (∑ i, ((c i).re : ℂ) * X i (j, k)) = 0 := by
      rw [← Finset.sum_add_distrib, ← add]; apply Finset.sum_congr rfl; intro i _
      rw [← add_mul, ← add_mul]; congr 1
      change (↑(c i).re : ℂ) + ↑(c i).re = c i + (starRingEnd ℂ) (c i)
      rw [Complex.add_conj]; push_cast; ring
    simpa [Complex.real_smul] using (show (∑ i, ((c i).re : ℂ) * X i (j, k)) = 0 by
      linear_combination sum / 2)
  apply Fintype.linearIndependent_iff.mpr; intro c h i
  have rot : ∑ j, ((-Complex.I) * c j) • X j = 0 := by
    simp only [← smul_smul, ← Finset.smul_sum, h, smul_zero]
  apply Complex.ext (real_zero c h i); simpa using real_zero _ rot i

-- Count points in a fiber, using the complex dimension, not twice the complex dimension.
private lemma fiber_card {κ σ E : Type*} [Fintype κ] [Fintype σ] [AddCommGroup E] [Module ℂ E]
    (T : C κ →ₗ[ℂ] E) (X : σ → C κ) (herm : ∀ i j k, star (X i (k, j)) = X i (j, k))
    (same : ∀ i j, T (X i) = T (X j)) (li : AffineIndependent ℝ X) :
    Fintype.card σ ≤ Fintype.card κ ^ 2 - finrank ℂ (LinearMap.range T) + 1 := by
  classical
  rcases isEmpty_or_nonempty σ with empty | inhabited
  · simp
  let o := Classical.choice inhabited
  let δ (i : {i : σ // i ≠ o}) := X i - X o
  have hr : LinearIndependent ℝ δ := (affineIndependent_iff_linearIndependent_vsub ℝ X o).mp li
  have hc : LinearIndependent ℂ δ := real_indep δ (fun i j k ↦ by simp [δ, herm]) hr
  have mem (i) : δ i ∈ LinearMap.ker T := by simp [δ, LinearMap.mem_ker, same i.val o]
  let f (i) : LinearMap.ker T := ⟨δ i, mem i⟩
  have bound :=
    (LinearIndependent.of_comp (LinearMap.ker T).subtype (v := f) hc).fintype_card_le_finrank
  have rank := T.finrank_range_add_finrank_ker
  have dim : finrank ℂ (C κ) = Fintype.card κ ^ 2 := by simp [C, pow_two]
  have count : Fintype.card {i : σ // i ≠ o} + 1 = Fintype.card σ := by
    have sub : Fintype.card {i : σ // i ≠ o} = Fintype.card σ - 1 := by
      calc Fintype.card {i : σ // i ≠ o} = Fintype.card σ - Fintype.card {i : σ // i = o} :=
             Fintype.card_subtype_compl (fun i : σ ↦ i = o)
           _ = _ := by rw [Fintype.card_subtype_eq]
    have hp := Fintype.card_pos_iff.mpr inhabited
    omega
  omega

private lemma gram_range {γ κ : Type*} [Fintype γ] [Fintype κ] (W : Matrix γ κ ℂ) :
    LinearMap.range (W * Wᴴ).mulVecLin = LinearMap.range W.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [mulVecLin_mul]; exact LinearMap.range_comp_le_range ..
  · exact rank_self_mul_conjTranspose W

private lemma choi_gram {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ]
    (K : κ → M α) : (MatrixMap.of_kraus K K).choi_matrix = V K * (V K)ᴴ := by
  rw [MatrixMap.choi_of_kraus]; ext i j
  simp [Matrix.sum_apply, Matrix.mul_apply, V, flat, vecMulVec_apply]

private lemma unit_choi {α : Type*} [Fintype α] [DecidableEq α] (U : unitaryGroup α ℂ) :
    (CPTPMap.ofUnitary U).choi = proj (flat U.val) := by
  have h : (CPTPMap.ofUnitary U).map =
      MatrixMap.of_kraus (fun _ : Unit ↦ U.val) (fun _ : Unit ↦ U.val) := by
    ext X : 1; simp [CPTPMap.ofUnitary, MatrixMap.conj, MatrixMap.of_kraus]; rfl
  change (CPTPMap.ofUnitary U).map.choi_matrix = _; rw [h, MatrixMap.choi_of_kraus]
  simp [proj]; rfl

private lemma flatten_sum {κ α : Type*} [Fintype κ] (K : κ → M α) (c : κ → ℂ) :
    V K *ᵥ c = flat (∑ i, c i • K i) := by
  funext p; simp [V, flat, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, mul_comm]

private lemma expansions {κ α : Type*} [Fintype α] [Fintype κ] (K : κ → M α) (c : κ → ℂ) :
    prodMap K (coeff c) = (∑ i, c i • K i)ᴴ * (∑ i, c i • K i) ∧
    outMap K (coeff c) = proj (flat (∑ i, c i • K i)) := by
  constructor
  · simp only [prodMap, Fintype.linearCombination_apply, Fintype.sum_prod_type, coeff,
      conjTranspose_sum, conjTranspose_smul, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; rw [mul_comm]
  · ext x y; simp only [outMap, Fintype.linearCombination_apply, Fintype.sum_prod_type, coeff,
      Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply, flat, Pi.star_apply, smul_eq_mul,
      star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

-- A positive mixture of unitary channels gives a second Gram factor of the Choi matrix.
-- Equality of the two Gram ranges expresses each unitary as a combination of the Kraus operators.
private lemma coordinates {κ σ α : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [Fintype σ]
    (K : κ → M α) (U : σ → unitaryGroup α ℂ) (p : σ → ℝ) (hp : ∀ j, 0 < p j)
    (eq : ∑ j, p j • (CPTPMap.ofUnitary (U j)).choi = V K * (V K)ᴴ) :
    ∃ c : σ → κ → ℂ, ∀ j, ∑ i, c j i • K i = (U j).val := by
  classical
  let B : Matrix (α × α) σ ℂ := of fun a j ↦ (Real.sqrt (p j) : ℂ) * flat (U j).val a
  have gram : B * Bᴴ = V K * (V K)ᴴ := by
    rw [← eq]; ext a b; simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
      unit_choi, proj, vecMulVec_apply, B, of_apply, conjTranspose_apply, Pi.star_apply, star_mul',
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    apply Finset.sum_congr rfl; intro j _
    have e : (Real.sqrt (p j) : ℂ) ^ 2 = (p j : ℂ) := by exact_mod_cast Real.sq_sqrt (hp j).le
    rw [show star (↑(Real.sqrt (p j)) : ℂ) = ↑(Real.sqrt (p j)) from Complex.conj_ofReal _]
    linear_combination flat (U j).val a * star (flat (U j).val b) * e
  have ranges : LinearMap.range B.mulVecLin = LinearMap.range (V K).mulVecLin :=
    (gram_range B).symm.trans <|
      (congrArg (fun M ↦ LinearMap.range M.mulVecLin) gram).trans (gram_range _)
  have ex (j) : ∃ c : κ → ℂ, ∑ i, c i • K i = (U j).val := by
    have inrange : B.col j ∈ LinearMap.range B.mulVecLin := ⟨Pi.single j 1, mulVec_single_one ..⟩
    have normalized := (LinearMap.range B.mulVecLin).smul_mem ((Real.sqrt (p j) : ℂ)⁻¹) inrange
    rw [ranges] at normalized; obtain ⟨c, hc⟩ := normalized
    refine ⟨c, ?_⟩; rw [mulVecLin_apply, flatten_sum] at hc
    ext a b; have h := congrFun hc (a, b)
    simpa [flat, Pi.smul_apply, smul_eq_mul, B, col_apply, ← mul_assoc,
      (Real.sqrt_pos.mpr (hp j)).ne'] using h
  choose c hc using ex
  exact ⟨c, hc⟩

private lemma bound {κ σ α : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [Fintype σ]
    (K : κ → M α) (U : σ → unitaryGroup α ℂ) (p : σ → ℝ) (hp : ∀ j, 0 < p j)
    (eq : ∑ j, p j • (CPTPMap.ofUnitary (U j)).choi = V K * (V K)ᴴ)
    (ind : AffineIndependent ℝ (fun j ↦ (CPTPMap.ofUnitary (U j)).choi)) :
    Fintype.card σ ≤ Fintype.card κ ^ 2 - finrank ℂ (LinearMap.range (prodMap K)) + 1 := by
  obtain ⟨c, hc⟩ := coordinates K U p hp eq
  let X (j : σ) := coeff (c j)
  have tr (j) : prodMap K (X j) = 1 := by
    rw [(expansions K (c j)).1, hc]; exact mem_unitaryGroup_iff'.mp (U j).2
  have out (j) : outMap K (X j) = (CPTPMap.ofUnitary (U j)).choi := by
    rw [(expansions K (c j)).2, hc, unit_choi]
  have ai : AffineIndependent ℝ X := by
    rcases isEmpty_or_nonempty σ with h | inhabited
    · exact affineIndependent_of_subsingleton ℝ X
    let j := Classical.choice inhabited
    rw [affineIndependent_iff_linearIndependent_vsub ℝ X j]
    apply LinearIndependent.of_comp ((outMap K).restrictScalars ℝ)
    simpa only [Function.comp_def, vsub_eq_sub, LinearMap.restrictScalars_apply, map_sub, out] using
      (affineIndependent_iff_linearIndependent_vsub ℝ _ j).mp ind
  exact fiber_card _ X (fun i j k ↦ by simp [X, coeff, star_mul', mul_comm])
    (fun i j ↦ (tr i).trans (tr j).symm) ai

private lemma rank_eq {κ α : Type*} [Fintype α] [DecidableEq α] [Fintype κ] (K : κ → M α)
    (li : LinearIndependent ℂ K) : (MatrixMap.of_kraus K K).choi_matrix.rank = Fintype.card κ := by
  rw [choi_gram, rank_self_mul_conjTranspose, rank_eq_finrank_span_cols]; apply finrank_span_eq_card
  apply Fintype.linearIndependent_iff.mpr; intro c h; apply Fintype.linearIndependent_iff.mp li
  ext i j; simpa [Matrix.sum_apply, V, flat, col_apply] using congrFun h (i, j)

end MixedRank

open MixedRank

/-- **Compression of a given unitary decomposition.** If a channel is given as a finite convex
combination of unitary conjugations, one can keep at most $r^2-s+1$ of the original unitaries,
with new positive probabilities. Here $r$ is the rank of its Choi matrix and $s$ is the complex
dimension of the span of all products $K_i^*K_j$ of a minimal Kraus family.

Source: M. Girard et al., *On the mixed-unitary rank of quantum channels*, Commun. Math. Phys.
394 (2022), no. 2, 919–951, [DOI](https://doi.org/10.1007/s00220-022-04412-y), read in
[arXiv:2003.14405v1, Theorem 3, pp. 10–11](https://arxiv.org/pdf/2003.14405v1#page=10),
Eq. (33), for the mixed-unitary rank bound. Selection from a specified decomposition and the
empty-index case are proved here. -/
public theorem exists_subdecomposition_of_choi_rank {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] {Φ : CPTPMap α α} {m : ℕ} (w : Fin m → ℝ) (U : Fin m → unitaryGroup α ℂ)
    (wn : ∀ j, 0 ≤ w j) (sw : ∑ j, w j = 1) (ew : ∑ j, w j • (CPTPMap.ofUnitary (U j)).map = Φ.map)
    (K : κ → Matrix α α ℂ) (rep : Φ.map = MatrixMap.of_kraus K K) (li : LinearIndependent ℂ K) :
    ∃ (N : ℕ) (p : Fin N → ℝ) (j : Fin N → Fin m),
      N ≤ Φ.choi.rank ^ 2 - finrank ℂ (Submodule.span ℂ (Set.range
        (fun ij : κ × κ ↦ (K ij.1)ᴴ * K ij.2))) + 1 ∧ Function.Injective j ∧
      (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧
      ∑ i, p i • (CPTPMap.ofUnitary (U (j i))).map = Φ.map := by
  classical
  let E := (MatrixMap.choi_equiv (A := α) (B := α) (R := ℂ)).restrictScalars ℝ
  let z (j : Fin m) := (CPTPMap.ofUnitary (U j)).choi
  have chw : ∑ j, w j • z j = Φ.choi := by simpa [E, z] using congrArg E ew
  have hull := mem_convexHull_of_exists_fintype w z wn sw (fun j ↦ Set.mem_range_self j) chw
  obtain ⟨σ, fs, Y, p, mem, ind, hp, sum, eq⟩ := eq_pos_convex_span_of_mem_convexHull hull
  choose index pick using fun j ↦ mem (Set.mem_range_self j)
  have inj : Function.Injective index := fun i j h ↦
    ind.injective ((pick i).symm.trans ((congrArg z h).trans (pick j)))
  let u (j : σ) := U (index j)
  have col (j : σ) : (CPTPMap.ofUnitary (u j)).choi = Y j := pick j
  have r : Φ.choi.rank = Fintype.card κ := by
    change Φ.map.choi_matrix.rank = _; rw [rep, rank_eq K li]
  have gram : Φ.choi = V K * (V K)ᴴ := by change Φ.map.choi_matrix = _; rw [rep, choi_gram]
  have n := bound K u p hp (by simpa only [col] using eq.trans gram) (by simpa only [col] using ind)
  let e := (Fintype.equivFin σ).symm
  refine ⟨_, p ∘ e, index ∘ e, ?_, inj.comp e.injective, fun j ↦ hp _, ?_, ?_⟩
  · rw [r, ← Fintype.range_linearCombination]; exact n
  · exact (e.sum_comp p).trans sum
  · apply E.injective; rw [map_sum]; simp only [map_smul, Function.comp_apply]
    change (∑ j, p (e j) • (CPTPMap.ofUnitary (u (e j))).choi) = Φ.choi
    simp_rw [col]; exact (e.sum_comp (fun j ↦ p j • Y j)).trans eq

/-- **Mixed-unitary rank bound.** A mixed-unitary channel of Choi rank $r$ has a decomposition
using at most $r^2-s+1$ unitary conjugations, where $s$ is the complex dimension of the span of
all $K_i^*K_j$ for a linearly independent Kraus family. The new probabilities are positive.

Source: M. Girard, D. Leung, J. Levick, C.-K. Li, V. Paulsen, Y. T. Poon and J. Watrous,
*On the mixed-unitary rank of quantum channels*, Commun. Math. Phys. 394 (2022), no. 2, 919–951,
[DOI](https://doi.org/10.1007/s00220-022-04412-y), read in
[arXiv:2003.14405v1, Theorem 3, p. 10](https://arxiv.org/pdf/2003.14405v1#page=10), Eq. (33).
The source assumes positive matrix dimension; the empty-index case is proved here. -/
public theorem IsMixedUnitary.exists_decomposition_of_choi_rank {α κ : Type*} [Fintype α]
    [DecidableEq α] [Fintype κ] {Φ : CPTPMap α α} (mix : IsMixedUnitary Φ)
    (K : κ → Matrix α α ℂ) (rep : Φ.map = MatrixMap.of_kraus K K) (li : LinearIndependent ℂ K) :
    ∃ (N : ℕ) (p : Fin N → ℝ) (U : Fin N → unitaryGroup α ℂ),
      N ≤ Φ.choi.rank ^ 2 - finrank ℂ (Submodule.span ℂ (Set.range
        (fun ij : κ × κ ↦ (K ij.1)ᴴ * K ij.2))) + 1 ∧ (∀ j, 0 < p j) ∧ ∑ j, p j = 1 ∧
      ∑ j, p j • (CPTPMap.ofUnitary (U j)).map = Φ.map := by
  obtain ⟨m, w, U, wn, sw, ew⟩ := mix
  obtain ⟨N, p, j, b, -, hp, sp, ep⟩ := exists_subdecomposition_of_choi_rank w U wn sw ew K rep li
  exact ⟨N, p, U ∘ j, b, hp, sp, ep⟩

end PhyslibExt.QuantumInfo.Channels
