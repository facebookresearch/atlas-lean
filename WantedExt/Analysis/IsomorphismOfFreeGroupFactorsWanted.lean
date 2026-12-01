/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.RingTheory.Idempotents
import Batteries.Util.ProofWanted

namespace MathlibExt.Analysis.IsomorphismOfFreeGroupFactorsWanted

open scoped ENNReal Pointwise

noncomputable section

/-- Coordinate reindexing is a unitary operator on an `ℓ²` space. -/
def reindexL2 {ι : Type*} (e : ι ≃ ι) :
    lp (fun _ : ι ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι ↦ ℂ) 2 where
  toFun f := ⟨fun i ↦ f (e i), by
    change Memℓp (fun i ↦ f (e i)) 2
    rw [memℓp_gen_iff (by norm_num)]
    simpa [Function.comp_def] using
      (e.summable_iff.mpr ((memℓp_gen_iff (by norm_num)).mp f.property))⟩
  invFun f := ⟨fun i ↦ f (e.symm i), by
    change Memℓp (fun i ↦ f (e.symm i)) 2
    rw [memℓp_gen_iff (by norm_num)]
    simpa [Function.comp_def] using
      (e.symm.summable_iff.mpr ((memℓp_gen_iff (by norm_num)).mp f.property))⟩
  left_inv f := by
    apply lp.ext
    funext i
    simp
  right_inv f := by
    apply lp.ext
    funext i
    simp
  map_add' f g := by
    apply lp.ext
    rfl
  map_smul' c f := by
    apply lp.ext
    rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    simpa using e.tsum_eq (fun i ↦ ‖f i‖ ^ (2 : ℝ≥0∞).toReal)

@[simp]
theorem reindexL2_symm {ι : Type*} (e : ι ≃ ι) :
    (reindexL2 e).symm = reindexL2 e.symm := by
  ext f i
  rfl

/-- The Hilbert space of square-summable complex functions indexed by `G`. -/
abbrev GroupL2 (G : Type*) := lp (fun _ : G ↦ ℂ) 2

/-- The left regular operator, with `(λ(g)ξ)(h) = ξ(g⁻¹h)`. -/
def leftRegularOperator (G : Type*) [Group G] (g : G) : GroupL2 G →L[ℂ] GroupL2 G :=
  (reindexL2 (Equiv.mulLeft g⁻¹)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem leftRegularOperator_apply (G : Type*) [Group G] (g : G) (ξ : GroupL2 G) (h : G) :
    leftRegularOperator G g ξ h = ξ (g⁻¹ * h) := rfl

/-- The left regular representation `λ : G → B(ℓ²(G))`. -/
def leftRegularRepresentation (G : Type*) [Group G] :
    G →* (GroupL2 G →L[ℂ] GroupL2 G) where
  toFun := leftRegularOperator G
  map_one' := by
    ext ξ h
    simp [leftRegularOperator_apply]
  map_mul' g k := by
    ext ξ h
    simp [leftRegularOperator_apply, mul_assoc]

@[simp]
theorem star_leftRegularOperator (G : Type*) [Group G] (g : G) :
    star (leftRegularOperator G g) = leftRegularOperator G g⁻¹ := by
  rw [leftRegularOperator, LinearIsometryEquiv.star_eq_symm, reindexL2_symm]
  simp [leftRegularOperator]

/-- The free group of rank `n`, represented as the free group on `Fin n`. -/
abbrev RankFreeGroup (n : ℕ) := FreeGroup (Fin n)

/-- The commutant `λ(Fₙ)'`, bundled as a concrete von Neumann algebra. -/
def freeGroupVonNeumannAlgebra (n : ℕ) :
    VonNeumannAlgebra (GroupL2 (RankFreeGroup n)) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ
    (Set.range (leftRegularRepresentation (RankFreeGroup n)))
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (Set.centralizer
      (Set.range (leftRegularRepresentation (RankFreeGroup n)) ∪
        star (Set.range (leftRegularRepresentation (RankFreeGroup n)))))) =
      Set.centralizer
        (Set.range (leftRegularRepresentation (RankFreeGroup n)) ∪
          star (Set.range (leftRegularRepresentation (RankFreeGroup n))))
    exact Set.centralizer_centralizer_centralizer _

/-- The type of elements of the free-group von Neumann factor `λ(Fₙ)'`. -/
abbrev FreeGroupFactor (n : ℕ) := (freeGroupVonNeumannAlgebra n).toStarSubalgebra

theorem mem_freeGroupVonNeumannAlgebra_iff (n : ℕ)
    (T : GroupL2 (RankFreeGroup n) →L[ℂ] GroupL2 (RankFreeGroup n)) :
    T ∈ freeGroupVonNeumannAlgebra n ↔
      ∀ g : RankFreeGroup n,
        leftRegularOperator (RankFreeGroup n) g * T =
          T * leftRegularOperator (RankFreeGroup n) g := by
  rw [show (T ∈ freeGroupVonNeumannAlgebra n) ↔
      T ∈ StarSubalgebra.centralizer ℂ
        (Set.range (leftRegularRepresentation (RankFreeGroup n))) from Iff.rfl]
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h g
    exact (h _ ⟨g, rfl⟩).1
  · intro h A hA
    obtain ⟨g, rfl⟩ := hA
    refine ⟨h g, ?_⟩
    change star (leftRegularOperator (RankFreeGroup n) g) * T =
      T * star (leftRegularOperator (RankFreeGroup n) g)
    rw [star_leftRegularOperator]
    exact h g⁻¹

/-- The compression `P A P` of a star algebra by a projection `P`, with `P` as its unit. -/
abbrev Compression {A : Type*} [Semiring A] [Star A] {P : A} (hP : IsStarProjection P) : Type _ :=
  hP.isIdempotentElem.Corner

instance compressionSMul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Star A] {P : A} (hP : IsStarProjection P) : SMul R (Compression hP) where
  smul c x := ⟨c • x.1, by
    rcases x.property with ⟨a, ha⟩
    refine ⟨c • a, ?_⟩
    rw [← ha]
    simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]⟩

instance compressionStar {A : Type*} [Semiring A] [StarRing A] {P : A}
    (hP : IsStarProjection P) : Star (Compression hP) where
  star x := ⟨star x.1, by
    rcases x.property with ⟨a, ha⟩
    refine ⟨star a, ?_⟩
    rw [← ha]
    simp only [star_mul, hP.isSelfAdjoint.star_eq]
    simp [mul_assoc]⟩

instance compressionStarRing {A : Type*} [Semiring A] [StarRing A] {P : A}
    (hP : IsStarProjection P) : StarRing (Compression hP) where
  star_involutive x := by
    apply Subtype.ext
    exact star_star x.1
  star_mul x y := by
    apply Subtype.ext
    exact star_mul x.1 y.1
  star_add x y := by
    apply Subtype.ext
    exact StarAddMonoid.star_add x.1 y.1

instance compressionModule {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Star A] {P : A} (hP : IsStarProjection P) : Module R (Compression hP) where
  one_smul x := by apply Subtype.ext; exact one_smul R x.1
  mul_smul a b x := by apply Subtype.ext; exact mul_smul a b x.1
  smul_zero a := by apply Subtype.ext; exact smul_zero a
  smul_add a x y := by apply Subtype.ext; exact smul_add a x.1 y.1
  add_smul a b x := by apply Subtype.ext; exact add_smul a b x.1
  zero_smul x := by apply Subtype.ext; exact zero_smul R x.1

instance compressionAlgebra {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Star A] {P : A} (hP : IsStarProjection P) : Algebra R (Compression hP) :=
  Algebra.ofModule
    (fun c x y ↦ by apply Subtype.ext; exact Algebra.smul_mul_assoc c x.1 y.1)
    (fun c x y ↦ by apply Subtype.ext; exact Algebra.mul_smul_comm c x.1 y.1)

instance compressionStarModule {R A : Type*} [CommSemiring R] [StarRing R]
    [Semiring A] [StarRing A] [Algebra R A] [StarModule R A]
    {P : A} (hP : IsStarProjection P) : StarModule R (Compression hP) where
  star_smul c x := by
    apply Subtype.ext
    exact star_smul c x.1

@[simp]
theorem compression_coe_smul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Star A] {P : A} (hP : IsStarProjection P) (c : R) (x : Compression hP) :
    (c • x : Compression hP).1 = c • x.1 := rfl

@[simp]
theorem compression_coe_star {A : Type*} [Semiring A] [StarRing A] {P : A}
    (hP : IsStarProjection P) (x : Compression hP) :
    (star x : Compression hP).1 = star x.1 := rfl

@[simp]
theorem compression_coe_one {A : Type*} [Semiring A] [Star A] {P : A}
    (hP : IsStarProjection P) : (1 : Compression hP).1 = P := rfl

@[simp]
theorem compression_coe_mul {A : Type*} [Semiring A] [Star A] {P : A}
    (hP : IsStarProjection P) (x y : Compression hP) :
    (x * y).1 = x.1 * y.1 := rfl

theorem compression_has_element_iff {A : Type*} [Semiring A] [Star A] {P x : A}
    (hP : IsStarProjection P) :
    (∃ y : Compression hP, y.1 = x) ↔ ∃ a : A, P * a * P = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · rintro ⟨a, ha⟩
    exact ⟨⟨x, ⟨a, ha⟩⟩, rfl⟩

/-- The positive answer to the distinct finite-rank free-group-factor isomorphism question. -/
def PairwiseFiniteRankIsomorphic : Prop :=
  ∀ n m : ℕ, 1 < n → 1 < m → n ≠ m →
    Nonempty (FreeGroupFactor n ≃⋆ₐ[ℂ] FreeGroupFactor m)

/-- The positive answer to the equivalent proper-compression question. -/
def EveryProperCompressionIsomorphic : Prop :=
  ∀ (n : ℕ), 1 < n → ∀ (P : FreeGroupFactor n) (hP : IsStarProjection P),
    P ≠ 0 → P ≠ 1 →
      Nonempty (FreeGroupFactor n ≃⋆ₐ[ℂ] Compression hP)

/-- The finite-rank free-group-factor isomorphism problem and its equivalent compression form. -/
def statement : Prop :=
  PairwiseFiniteRankIsomorphic ∧
      EveryProperCompressionIsomorphic ∧
      (PairwiseFiniteRankIsomorphic ↔ EveryProperCompressionIsomorphic)

end
/--
Resolved true: Target is the conjunction PairwiseFiniteRankIsomorphic (commutants λ(F_n)' ≅
λ(F_m)' for n,m>1) ∧ EveryProperCompressionIsomorphic ∧ their iff. The Lean theorem gives normal
trace-preserving isomorphisms of all interpolated factors L(F_r), r∈(1,∞]; integer r uses the
bicommutant λ(F_n)'' and non-integer r uses corners of L(F_2)⊗B(ℓ²) of trace (r-1)^{-1/2}. The
first conjunct follows via the standard spatial isomorphism λ(G)'≅λ(G)''; the second needs the
standard facts that projections in a II_1 factor are classified by trace and corners of equal
trace in a II_∞ factor are conjugate (a corner whose parameter is an integer is reached by
compressing twice); the iff is then trivial. Adequacy closes as source_faithful. An independent
two-kernel replay receipt exists for the exact Comparator theorem, and that theorem implies all
three conjuncts of the existing target via the standard identification λ(G)'≅λ(G)'' and trace
classification of projections in II_1/II_∞ factors. A leading expert's paper builds on the
result. This records only the registered targets as externally resolved. Retained companion
definitions are not promoted to proved or wanted assertions; no external proof was replayed or
imported by this migration. Source: OpenAI, 'An isomorphism of the free group factors' (Sept 23,
2026), family 287,
https://raw.githubusercontent.com/openai/math/main/preprints/An-isomorphism-of-the-free-group-factors-September-23-2026/An-isomorphism-of-the-free-group-factors-September-23-2026.pdf;
cert-machine (Carlos Toledo), GitHub Actions corpus run, lane K, independent replay of
ComparatorChallenges/InterpolatedFactors (solution module
OAI.Analysis.InterpolatedFactors.Interpolation; config has definition_names [] and permitted
axioms propext, Quot.sound, Classical.choice),
https://github.com/carlostoledo1891/cert-machine/blob/main/corpus/openai-math/kernel-runs/38019899278/InterpolatedFactors.json;
D. Shlyakhtenko, On the Isomorphism of Semicircular Algebras, arXiv:2610.19590,
https://arxiv.org/abs/2610.19590; OpenAI Aftermath wiki result page,
https://openai-aftermath.mathnt.net/index.php?title=Isomorphism_of_the_free_group_factors. Moved
from `OpenConjectures/Analysis/IsomorphismOfFreeGroupFactors`.
-/
theorem_wanted statement_holds : statement

end MathlibExt.Analysis.IsomorphismOfFreeGroupFactorsWanted
