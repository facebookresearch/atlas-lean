/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.DoubleCentering
public import MathlibExt.LinearAlgebra.Matrix.GeneralizedMatrixDecomposition

/-! # Generalized matrix decomposition and its biplot -/

@[expose] public section

namespace WantedExt.Biology.GeneralizedMatrixDecompositionWanted

open Matrix Matrix.GeneralizedMatrixDecomposition
open Matrix.EckartYoungFrobenius
open scoped MatrixOrder

/-- The matrix `U diag(s) Vᵀ` of factors `U`, `V` and diagonal entries `s`. -/
noncomputable def reconstruction {n p q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (V : Matrix (Fin p) (Fin q) ℝ) (s : Fin q → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  U * diagonal s * Vᵀ

private theorem weightedFrobSq_nonneg {n p : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hH : H.PosSemidef) (hR : R.PosSemidef) (A : Matrix (Fin n) (Fin p) ℝ) :
    0 ≤ weightedFrobSq H R A := by
  rw [weightedFrobSq_eq_frobSq_sqrt hH hR, frobSq_eq_norm_sq]
  exact sq_nonneg _

private theorem sqrt_transpose {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt H)ᵀ = CFC.sqrt H :=
  (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.isSymm

private theorem weighted_gram {n q : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin q) ℝ} (hH : H.PosSemidef) :
    Bᵀ * H * B = (CFC.sqrt H * B)ᵀ * (CFC.sqrt H * B) := by
  rw [transpose_mul, sqrt_transpose]
  conv_lhs => rw [← CFC.sqrt_mul_sqrt_self H hH.nonneg]
  simp only [Matrix.mul_assoc]

private theorem weightedFrobSq_residual_eq_identity {n p q : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} (hH : H.PosSemidef) (hR : R.PosSemidef)
    (U : Matrix (Fin n) (Fin q) ℝ) (V : Matrix (Fin p) (Fin q) ℝ) (s : Fin q → ℝ) :
    weightedFrobSq H R (X - reconstruction U V s) =
      weightedFrobSq 1 1
        (whiten H R X - reconstruction (CFC.sqrt H * U) (CFC.sqrt R * V) s) := by
  rw [weightedFrobSq_eq_frobSq_sqrt hH hR,
    weightedFrobSq_eq_frobSq_sqrt PosSemidef.one PosSemidef.one]
  simp only [CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one]
  congr 1
  simp only [Matrix.mul_sub, Matrix.sub_mul, whiten, reconstruction, transpose_mul,
    sqrt_transpose, Matrix.mul_assoc]

private theorem weightedFrobSq_reconstruction {n p q : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {U : Matrix (Fin n) (Fin q) ℝ} {V : Matrix (Fin p) (Fin q) ℝ}
    {s : Fin q → ℝ} (hU : Uᵀ * H * U = 1) (hV : Vᵀ * R * V = 1) :
    weightedFrobSq H R (reconstruction U V s) = ∑ k, s k ^ 2 := by
  have hcross :
      (reconstruction U V s * R * (reconstruction U V s)ᵀ * H).trace =
        ∑ k, s k * (Uᵀ * H * reconstruction U V s * R * V) k k := by
    rw [reconstruction, transpose_mul, transpose_mul, diagonal_transpose, transpose_transpose]
    calc
      _ = (((U * diagonal s * Vᵀ) * R * V * diagonal s) * (Uᵀ * H)).trace := by
        simp only [Matrix.mul_assoc]
      _ = ((Uᵀ * H * (U * diagonal s * Vᵀ) * R * V) * diagonal s).trace := by
        rw [trace_mul_comm]
        simp only [Matrix.mul_assoc]
      _ = _ := by simp [trace, diag, mul_diagonal, mul_comm]
  have hgram : Uᵀ * H * reconstruction U V s * R * V = diagonal s := by
    calc
      _ = (Uᵀ * H * U) * diagonal s * (Vᵀ * R * V) := by
        simp only [reconstruction, Matrix.mul_assoc]
      _ = diagonal s := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
  rw [weightedFrobSq, hcross, hgram]
  simp [pow_two]

private theorem sum_variable_energies {p q : ℕ} {V : Matrix (Fin p) (Fin q) ℝ}
    (hV : Vᵀ * V = 1) (s : Fin q → ℝ) :
    (∑ k, s k ^ 2) = ∑ j, ∑ k, V j k ^ 2 * s k ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := congrArg (fun B : Matrix (Fin q) (Fin q) ℝ ↦ B k k) hV
  have he : ∑ j, V j k ^ 2 = 1 := by simpa [Matrix.mul_apply, pow_two] using hk
  rw [← Finset.sum_mul, he, one_mul]

/-- `(U₀, V₀, s)` are leading singular triplets of `A`: `U₀ᵀ U₀ = I`, `V₀ᵀ V₀ = I`,
`A V₀ = U₀ diag(s)`, `Aᵀ U₀ = V₀ diag(s)`, and `s m` is the `m`-th singular value of `A`, indexed
from zero. -/
noncomputable def LeadingTriplets {n p q : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (U₀ : Matrix (Fin n) (Fin q) ℝ) (V₀ : Matrix (Fin p) (Fin q) ℝ)
    (s : Fin q → ℝ) : Prop :=
  U₀ᵀ * U₀ = 1 ∧ V₀ᵀ * V₀ = 1 ∧
    A * V₀ = U₀ * diagonal s ∧ Aᵀ * U₀ = V₀ * diagonal s ∧
    ∀ m, s m = (Matrix.toEuclideanLin A).singularValues m.val

private theorem LeadingTriplets.isGMDSolution {n p q : ℕ}
    {A : Matrix (Fin n) (Fin p) ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    {V : Matrix (Fin p) (Fin q) ℝ} {s : Fin q → ℝ}
    (htrip : LeadingTriplets A U V s) (hq : q ≤ A.rank) :
    IsGMDSolution 1 1 A U s V := by
  have hs : s = fun k : Fin q ↦ singularSeq A k := by
    funext k
    simpa [singularSeq] using htrip.2.2.2.2 k
  have hf : IsGMDFeasible 1 1 U s V := by
    refine ⟨by simpa using htrip.1, by simpa using htrip.2.1, ?_⟩
    intro k
    rw [hs]
    exact (Matrix.toEuclideanLin A).singularValues_nonneg k
  have hres₁ : weightedFrobSq 1 1 (A - reconstruction U V s) =
      weightedFrobSq 1 1 A - ∑ k, s k ^ 2 := by
    simpa [reconstruction] using residual_eq_sub_component_energy
      (X := A) isHermitian_one isHermitian_one hf (by simpa using htrip.2.2.1)
  obtain ⟨U₀, s₀, V₀, hsol₀, hs₀, _, _, _, htail₀⟩ := identity_gmd A hq
  have hres₀ : weightedFrobSq 1 1 (A - U₀ * diagonal s₀ * V₀ᵀ) =
      weightedFrobSq 1 1 A - ∑ k, s₀ k ^ 2 :=
    residual_eq_sub_component_energy isHermitian_one isHermitian_one hsol₀.1
      (by simpa using (hsol₀.duality PosDef.one PosDef.one).1)
  have hres : weightedFrobSq 1 1 (A - reconstruction U V s) = singularTailSq A q := by
    calc
      _ = weightedFrobSq 1 1 A - ∑ k, s k ^ 2 := hres₁
      _ = weightedFrobSq 1 1 A - ∑ k, s₀ k ^ 2 := by rw [hs, hs₀]
      _ = weightedFrobSq 1 1 (A - U₀ * diagonal s₀ * V₀ᵀ) := hres₀.symm
      _ = singularTailSq A q := htail₀
  refine ⟨hf, fun U' s' V' _ ↦ ?_⟩
  change weightedFrobSq 1 1 (A - reconstruction U V s) ≤
    weightedFrobSq 1 1 (A - reconstruction U' V' s')
  rw [hres, weightedFrobSq_eq_frobSq_sqrt PosSemidef.one PosSemidef.one]
  simp only [CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one]
  exact singularTailSq_le_frobSq_sub A _
    ((Matrix.rank_mul_le_left _ _).trans (by simpa using
      (U' * diagonal s').rank_le_card_width))

private theorem LeadingTriplets.weightedSolution {n p q : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} {U₀ : Matrix (Fin n) (Fin q) ℝ}
    {V₀ : Matrix (Fin p) (Fin q) ℝ} {s : Fin q → ℝ}
    (htrip : LeadingTriplets (whiten H R X) U₀ V₀ s)
    (hH : H.PosDef) (hR : R.PosDef) (hq : q ≤ X.rank) :
    let U := (CFC.sqrt H)⁻¹ * U₀
    let V := (CFC.sqrt R)⁻¹ * V₀
    IsGMDSolution H R X U s V := by
  dsimp only
  let U := (CFC.sqrt H)⁻¹ * U₀
  let V := (CFC.sqrt R)⁻¹ * V₀
  have hunit {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.PosDef) :
      IsUnit (CFC.sqrt B).det :=
    (isUnit_iff_isUnit_det _).mp
      ((CFC.isUnit_sqrt_iff _ hB.posSemidef.nonneg).mpr hB.isUnit)
  have hU : CFC.sqrt H * U = U₀ := by
    exact Matrix.mul_nonsing_inv_cancel_left _ _ (hunit hH)
  have hV : CFC.sqrt R * V = V₀ := by
    exact Matrix.mul_nonsing_inv_cancel_left _ _ (hunit hR)
  have hq' : q ≤ (whiten H R X).rank := by
    rwa [rank_whiten_of_posDef hH hR X]
  have hA := htrip.isGMDSolution hq'
  have hf : IsGMDFeasible H R U s V := by
    refine ⟨?_, ?_, hA.1.2.2⟩
    · rw [weighted_gram hH.posSemidef, hU]
      exact htrip.1
    · rw [weighted_gram hR.posSemidef, hV]
      exact htrip.2.1
  refine ⟨hf, fun U' s' V' hf' ↦ ?_⟩
  have hfA : IsGMDFeasible 1 1 (CFC.sqrt H * U') s' (CFC.sqrt R * V') := by
    refine ⟨?_, ?_, hf'.2.2⟩
    · simpa only [Matrix.mul_one] using (weighted_gram hH.posSemidef (B := U')).symm.trans hf'.1
    · simpa only [Matrix.mul_one] using (weighted_gram hR.posSemidef (B := V')).symm.trans hf'.2.1
  change weightedFrobSq H R (X - reconstruction U V s) ≤
    weightedFrobSq H R (X - reconstruction U' V' s')
  rw [weightedFrobSq_residual_eq_identity hH.posSemidef hR.posSemidef,
    weightedFrobSq_residual_eq_identity hH.posSemidef hR.posSemidef]
  simpa only [reconstruction, hU, hV] using
    hA.2 (CFC.sqrt H * U') s' (CFC.sqrt R * V') hfA

/-- The positive singular values of `A` are pairwise distinct: two indices with the same positive
singular value are equal. -/
noncomputable def DistinctPositiveSingularValues {n p : ℕ}
    (A : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∀ a b : ℕ, 0 < (Matrix.toEuclideanLin A).singularValues a →
    0 < (Matrix.toEuclideanLin A).singularValues b →
    (Matrix.toEuclideanLin A).singularValues a =
      (Matrix.toEuclideanLin A).singularValues b → a = b

/-- Factor triples `(U, V, s)` and `(U', V', s')` are equivalent when one permutation `π` of the
components and signs `ε m = ±1` give `U' i m = ε m * U i (π m)`, `V' j m = ε m * V j (π m)` and
`s' m = s (π m)`. -/
def EquivalentComponents {n p q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (V : Matrix (Fin p) (Fin q) ℝ) (s : Fin q → ℝ)
    (U' : Matrix (Fin n) (Fin q) ℝ) (V' : Matrix (Fin p) (Fin q) ℝ)
    (s' : Fin q → ℝ) : Prop :=
  ∃ (π : Equiv.Perm (Fin q)) (ε : Fin q → ℝ),
    (∀ m, ε m = 1 ∨ ε m = -1) ∧
    (∀ i m, U' i m = ε m * U i (π m)) ∧
    (∀ j m, V' j m = ε m * V j (π m)) ∧
    ∀ m, s' m = s (π m)

private theorem equivalentComponents_of_canonical {n p q : ℕ}
    {U Uc U' : Matrix (Fin n) (Fin q) ℝ} {V Vc V' : Matrix (Fin p) (Fin q) ℝ}
    {s s' d : Fin q → ℝ}
    (h : ∃ (π : Equiv.Perm (Fin q)) (ε : Fin q → ℝ), ∀ j,
      (ε j = 1 ∨ ε j = -1) ∧ s (π j) = d j ∧
        U.col (π j) = ε j • Uc.col j ∧ V.col (π j) = ε j • Vc.col j)
    (h' : ∃ (π : Equiv.Perm (Fin q)) (ε : Fin q → ℝ), ∀ j,
      (ε j = 1 ∨ ε j = -1) ∧ s' (π j) = d j ∧
        U'.col (π j) = ε j • Uc.col j ∧ V'.col (π j) = ε j • Vc.col j) :
    EquivalentComponents U V s U' V' s' := by
  obtain ⟨π, ε, hε⟩ := h
  obtain ⟨π', ε', hε'⟩ := h'
  let ρ : Equiv.Perm (Fin q) := π'.symm.trans π
  let δ : Fin q → ℝ := fun m ↦ ε' (π'.symm m) * ε (π'.symm m)
  refine ⟨ρ, δ, ?_, ?_, ?_, ?_⟩
  · intro m
    rcases (hε' (π'.symm m)).1 with h' | h' <;>
      rcases (hε (π'.symm m)).1 with h | h <;>
      simp [δ, h, h']
  · intro i m
    let j := π'.symm m
    have hU := congrFun (hε j).2.2.1 i
    have hU' := congrFun (hε' j).2.2.1 i
    rcases (hε' j).1 with h' | h' <;> rcases (hε j).1 with h | h <;>
      simp [j, ρ, δ, h, h'] at hU hU' ⊢ <;> linarith
  · intro i m
    let j := π'.symm m
    have hV := congrFun (hε j).2.2.2 i
    have hV' := congrFun (hε' j).2.2.2 i
    rcases (hε' j).1 with h' | h' <;> rcases (hε j).1 with h | h <;>
      simp [j, ρ, δ, h, h'] at hV hV' ⊢ <;> linarith
  · intro m
    let j := π'.symm m
    have hs := (hε j).2.1
    have hs' := (hε' j).2.1
    simpa [j, ρ] using hs'.trans hs.symm

/-- The biplot projection onto components `a` and `b`: `x ↦ (∑ⱼ xⱼ V j a, ∑ⱼ xⱼ V j b)`, used for
both observed and new samples. -/
noncomputable def biplotProjection {p q : ℕ} (V : Matrix (Fin p) (Fin q) ℝ)
    (a b : Fin q) (x : Fin p → ℝ) : ℝ × ℝ :=
  (∑ j, x j * V j a, ∑ j, x j * V j b)

/-- The centering matrix `J = I_n − (1/n) 𝟙𝟙ᵀ` on sample indices. -/
noncomputable def centeringMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.of (fun _ _ => (n : ℝ)⁻¹)

/-- The sample similarity kernel `−½ J D J` of squared dissimilarities `D`, with `J` the centering
matrix. -/
noncomputable def distanceKernel {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (- (1 / 2 : ℝ)) • (centeringMatrix n * D * centeringMatrix n)

/-- The squared Euclidean distances between rows of `X`: entry `(i, k)` is `∑ⱼ (X i j − X k j)²`. -/
noncomputable def squaredRowDistances {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i k => ∑ j, (X i j - X k j) ^ 2)

private theorem IsGMDSolution.prefix {n p q k : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} {X : Matrix (Fin n) (Fin p) ℝ}
    {U : Matrix (Fin n) (Fin q) ℝ} {V : Matrix (Fin p) (Fin q) ℝ} {s : Fin q → ℝ}
    (hs : IsGMDSolution H 1 X U s V) (hH : H.PosSemidef)
    (hanti : Antitone s) (hk : k ≤ q) :
    let U' := U.submatrix id (Fin.castLE hk)
    let V' := V.submatrix id (Fin.castLE hk)
    let s' := fun i : Fin k => s (Fin.castLE hk i)
    IsGMDSolution H 1 X U' s' V' ∧
      weightedFrobSq H 1 (X - reconstruction U' V' s') =
        weightedFrobSq H 1 X - ∑ i, s' i ^ 2 := by
  simpa only [reconstruction] using
    Matrix.GeneralizedMatrixDecomposition.IsGMDSolution.prefix hs hH hanti hk

/-- Generalized matrix decomposition of a column-centered real matrix of rank `K`.
For positive definite sample and variable kernels, the leading `q ≤ K` singular triplets
of `H^{1/2} X R^{1/2}` give a global constrained minimizer after multiplication by
`H^{-1/2}` and `R^{-1/2}`. Distinct positive singular values make every minimizer equivalent
under component permutations and common signs. Identity kernels give truncated SVD.
For positive semidefinite `H` and `R = I`, every GMD solution with nonincreasing values
has a two-component GMD solution given by its first two columns when `2 ≤ q`.
These columns define the sample, variable, and new-sample biplot, with explained variability
measured by the decrease in weighted squared loss. Total-energy and variable-share identities
hold for every exact reconstruction with `Uᵀ H U = I` and `Vᵀ V = I`.
Statistical fractions require positive total energy. Semidefinite kernels alone carry
no assertion of feasibility or existence. Double-centered squared Euclidean row distances
recover the sample Gram matrix.

Sources: Y. Wang, T. W. Randolph, A. Shojaie, J. Ma, "The generalized matrix decomposition
biplot and its application to microbiome data", mSystems 4:e00504-19 (2019), Materials
and Methods, Equation 3 and Proposition 1, and Discussion,
https://doi.org/10.1128/mSystems.00504-19;
G. I. Allen, L. Grosenick, J. Taylor, "A generalized least-square matrix decomposition",
Journal of the American Statistical Association 109(505) (2014), 145–159,
Section 2.2, problem (4), and Section 2.3, Theorem 1 and Corollary 4,
https://doi.org/10.1080/01621459.2013.852978. -/
public theorem generalizedMatrixDecomposition_biplot
    (n p K q : ℕ) (X : Matrix (Fin n) (Fin p) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (hcenter : ∀ j, ∑ i, X i j = 0) (hrank : X.rank = K) (hq : q ≤ K)
    (hH : H.PosSemidef) (hR : R.PosSemidef) :
    distanceKernel (squaredRowDistances X) = X * Xᵀ ∧
    (∀ A : Matrix (Fin n) (Fin p) ℝ, 0 ≤ weightedFrobSq H R A) ∧
    (H.PosDef → R.PosDef →
      let A := CFC.sqrt H * X * CFC.sqrt R
      (∃ (U₀ : Matrix (Fin n) (Fin q) ℝ) (V₀ : Matrix (Fin p) (Fin q) ℝ)
          (s : Fin q → ℝ), LeadingTriplets A U₀ V₀ s) ∧
      ∀ (U₀ : Matrix (Fin n) (Fin q) ℝ) (V₀ : Matrix (Fin p) (Fin q) ℝ)
        (s : Fin q → ℝ), LeadingTriplets A U₀ V₀ s →
        let U := (CFC.sqrt H)⁻¹ * U₀
        let V := (CFC.sqrt R)⁻¹ * V₀
        IsGMDSolution H R X U s V ∧
        weightedFrobSq H R (reconstruction U V s) = ∑ m, s m ^ 2 ∧
        weightedFrobSq H R X =
          weightedFrobSq H R (X - reconstruction U V s) + ∑ m, s m ^ 2 ∧
        (DistinctPositiveSingularValues A →
          ∀ (U' : Matrix (Fin n) (Fin q) ℝ) (V' : Matrix (Fin p) (Fin q) ℝ)
            (s' : Fin q → ℝ), IsGMDSolution H R X U' s' V' →
            EquivalentComponents U V s U' V' s') ∧
        (H = 1 → R = 1 → IsGMDSolution 1 1 X U₀ s V₀)) ∧
    (∀ (U : Matrix (Fin n) (Fin q) ℝ) (V : Matrix (Fin p) (Fin q) ℝ)
        (s : Fin q → ℝ), IsGMDSolution H 1 X U s V → Antitone s →
      (∑ m, s m ^ 2) = ∑ j, ∑ m, V j m ^ 2 * s m ^ 2 ∧
      ∀ htwo : 2 ≤ q,
        let a := Fin.castLE htwo (0 : Fin 2)
        let b := Fin.castLE htwo (1 : Fin 2)
        let U₂ := U.submatrix id (Fin.castLE htwo)
        let V₂ := V.submatrix id (Fin.castLE htwo)
        let s₂ := fun m : Fin 2 => s (Fin.castLE htwo m)
        (∀ i, biplotProjection V a b (X i) = ((X * V) i a, (X * V) i b)) ∧
        (∀ j, biplotProjection V a b (Pi.single j 1) = (V j a, V j b)) ∧
        (∀ x : Fin p → ℝ, biplotProjection V a b x =
          (∑ j, x j * V j a, ∑ j, x j * V j b)) ∧
        IsGMDSolution H 1 X U₂ s₂ V₂ ∧
        (0 < weightedFrobSq H 1 X →
          (weightedFrobSq H 1 X -
              weightedFrobSq H 1 (X - reconstruction U₂ V₂ s₂)) /
              weightedFrobSq H 1 X =
            (s a ^ 2 + s b ^ 2) / (X * Xᵀ * H).trace ∧
          0 ≤ (s a ^ 2 + s b ^ 2) / (X * Xᵀ * H).trace ∧
          (s a ^ 2 + s b ^ 2) / (X * Xᵀ * H).trace ≤ 1)) ∧
    (∀ (U : Matrix (Fin n) (Fin q) ℝ) (V : Matrix (Fin p) (Fin q) ℝ)
        (s : Fin q → ℝ), X = reconstruction U V s →
      Uᵀ * H * U = 1 → Vᵀ * V = 1 →
      weightedFrobSq H 1 X = ∑ m, s m ^ 2 ∧
      weightedFrobSq H 1 X = ∑ j, ∑ m, V j m ^ 2 * s m ^ 2 ∧
      (0 < weightedFrobSq H 1 X →
        (∀ j, 0 ≤ (∑ m, V j m ^ 2 * s m ^ 2) / weightedFrobSq H 1 X) ∧
        (∑ j, (∑ m, V j m ^ 2 * s m ^ 2) / weightedFrobSq H 1 X) = 1)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hc : centeringMatrix n = Matrix.centering (Fin n) := by
      ext i j
      simp [centeringMatrix, Matrix.centering]
    change (- (1 / 2 : ℝ)) •
      (centeringMatrix n * Matrix.sqEuclideanDistMatrix X * centeringMatrix n) = X * Xᵀ
    rw [hc]
    exact Matrix.double_center_sqEuclideanDist_of_centered hcenter
  · exact fun A ↦ weightedFrobSq_nonneg hH hR A
  · intro hH' hR'
    dsimp only
    have hqA : q ≤ (whiten H R X).rank := by
      rwa [rank_whiten_of_posDef hH' hR' X, hrank]
    constructor
    · obtain ⟨U₀, s, V₀, hsol, hs, _, _, _, _⟩ := identity_gmd (whiten H R X) hqA
      have hdual := hsol.duality PosDef.one PosDef.one
      refine ⟨U₀, V₀, s, ?_⟩
      refine ⟨by simpa using hsol.1.1, by simpa using hsol.1.2.1, ?_, ?_, ?_⟩
      · change whiten H R X * V₀ = U₀ * diagonal s
        simpa only [Matrix.mul_one] using hdual.1
      · change (whiten H R X)ᵀ * U₀ = V₀ * diagonal s
        simpa only [Matrix.mul_one] using hdual.2.1.symm
      · intro m
        rw [hs]
        rfl
    · intro U₀ V₀ s htrip
      let U := (CFC.sqrt H)⁻¹ * U₀
      let V := (CFC.sqrt R)⁻¹ * V₀
      have hsol : IsGMDSolution H R X U s V :=
        htrip.weightedSolution hH' hR' (hrank ▸ hq)
      have hrecon : weightedFrobSq H R (reconstruction U V s) = ∑ m, s m ^ 2 :=
        weightedFrobSq_reconstruction hsol.1.1 hsol.1.2.1
      have hres := residual_eq_sub_component_energy hH'.isHermitian hR'.isHermitian hsol.1
        (hsol.duality hH' hR').1
      refine ⟨hsol, hrecon, ?_, ?_, ?_⟩
      · dsimp only [reconstruction]
        linarith
      · intro hdistinct U' V' s' hsol'
        have hrange : (whiten H R X).rank =
            Module.finrank ℝ (Matrix.toEuclideanLin (whiten H R X)).range :=
          (whiten H R X).rank_eq_finrank_range_toLin
            (EuclideanSpace.basisFun _ ℝ).toBasis (EuclideanSpace.basisFun _ ℝ).toBasis
        have hpos (j : Fin (whiten H R X).rank) :
            0 < (Matrix.toEuclideanLin (whiten H R X)).singularValues j := by
          apply (Matrix.toEuclideanLin (whiten H R X)).singularValues_pos_iff_lt_finrank_range.mpr
          rw [← hrange]
          exact j.isLt
        have hd : Function.Injective
            (fun j : Fin (whiten H R X).rank ↦ singularSeq (whiten H R X) j) := by
          intro a b hab
          apply Fin.ext
          change (Matrix.toEuclideanLin (whiten H R X)).singularValues a =
            (Matrix.toEuclideanLin (whiten H R X)).singularValues b at hab
          exact hdistinct a b (hpos a) (hpos b) hab
        exact equivalentComponents_of_canonical
          (hsol.exists_signed_permutation hH' hR' (hrank ▸ hq) hd)
          (hsol'.exists_signed_permutation hH' hR' (hrank ▸ hq) hd)
      · rintro rfl rfl
        have hq' : q ≤ (whiten 1 1 X).rank := by
          simpa [whiten, CFC.sqrt_one] using (hrank ▸ hq)
        simpa [U, V, whiten, CFC.sqrt_one] using
          htrip.isGMDSolution hq'
  · intro U V s hs hanti
    refine ⟨sum_variable_energies (by simpa using hs.1.2.1) s, ?_⟩
    intro htwo
    have hp := IsGMDSolution.prefix hs hH hanti htwo
    dsimp only at hp ⊢
    refine ⟨?_, ?_, ?_, hp.1, ?_⟩
    · intro i
      simp [biplotProjection, Matrix.mul_apply]
    · intro j
      ext <;> simp [biplotProjection, Pi.single_apply]
    · intro x
      rfl
    · intro ht
      have hp' : weightedFrobSq H 1
          (X - reconstruction (U.submatrix id (Fin.castLE htwo))
            (V.submatrix id (Fin.castLE htwo))
            (fun m : Fin 2 ↦ s (Fin.castLE htwo m))) =
          weightedFrobSq H 1 X -
            (s (Fin.castLE htwo (0 : Fin 2)) ^ 2 +
              s (Fin.castLE htwo (1 : Fin 2)) ^ 2) := by
        simpa [Fin.sum_univ_two] using hp.2
      have hres := weightedFrobSq_nonneg hH PosSemidef.one
        (X - reconstruction (U.submatrix id (Fin.castLE htwo))
          (V.submatrix id (Fin.castLE htwo))
          (fun m : Fin 2 ↦ s (Fin.castLE htwo m)))
      have hden : weightedFrobSq H 1 X = (X * Xᵀ * H).trace := by
        simp [weightedFrobSq]
      have hsum_le :
          s (Fin.castLE htwo (0 : Fin 2)) ^ 2 + s (Fin.castLE htwo (1 : Fin 2)) ^ 2 ≤
            weightedFrobSq H 1 X := by
        rw [hp'] at hres
        linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [hp', hden]
        ring
      · rw [← hden]
        exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) ht.le
      · rw [← hden]
        exact (div_le_one ht).2 hsum_le
  · intro U V s hX hU hV
    have henergy : weightedFrobSq H 1 X = ∑ m, s m ^ 2 := by
      rw [hX]
      exact weightedFrobSq_reconstruction hU (by simpa using hV)
    have hvariables := sum_variable_energies hV s
    refine ⟨henergy, henergy.trans hvariables, ?_⟩
    intro ht
    refine ⟨?_, ?_⟩
    · intro j
      exact div_nonneg
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) ht.le
    · rw [← Finset.sum_div, ← hvariables, ← henergy, div_self ht.ne']

end WantedExt.Biology.GeneralizedMatrixDecompositionWanted
