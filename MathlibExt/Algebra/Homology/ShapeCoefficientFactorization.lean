/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.ShapeCoefficientUniversality

/-!
# Fixed coefficient parts and their actual universal factorization

For every shape, extracted original coefficients form a compatible family. Reconstruction
is a section of extraction, and compatible families are equivalent to the actual fixed
points of the coefficient projection. A function factors uniquely through extraction
exactly when it is unchanged by that projection.

The actual integer nilpotent-loop evaluation does not satisfy this condition and cannot
factor through original coefficients. No loop-free or expected-equivalence hypothesis is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uI uC vC uD vD uX

namespace CategoryTheory.NatTrans

section General

variable {ι : Type uI} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

/-- In independently universe-indexed zero-morphism categories with zero-preserving
`F,G`, for any actual shape `c` and reader transformation `θ`, extraction gives the
compatible family \(E_c(\theta)=(a_i)\), where `a_i` is the original constant-test
coefficient. Edge agreement is proved for every edge, including equal endpoints.

Source: constructed here from the original coefficient extraction and edge agreement. -/
def extractedShapeCoefficientFamily (c : ComplexShape ι)
    (θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) :
    {a : ι → (F ⟶ G) // ∀ i j, c.Rel i j → a i = a j} :=
  ⟨fun i => shapeCoefficient c θ i, by
    intro i j hij
    exact shapeCoefficient_eq_of_edge c θ hij⟩

/-- In the same independent zero-morphism setting with zero-preserving `F,G`, any actual
compatible family is retained by extraction after its constructed family map:
\(E_c(A_a)=a\). No loop-free or connectedness condition is supplied.

Source: derived here from the original coefficient-family left inverse. -/
theorem extractedShapeCoefficientFamily_reconstruct (c : ComplexShape ι)
    (a : {a : ι → (F ⟶ G) // ∀ i j, c.Rel i j → a i = a j}) :
    extractedShapeCoefficientFamily c (mapHomologicalComplexFamily c a.val a.property) = a := by
  apply Subtype.ext
  funext i
  exact shapeCoefficient_mapHomologicalComplexFamily c a.val a.property i

/-- For any actual shape in the independent zero-morphism setting, extraction retains
the original family after coefficient projection:
\(E_c(\pi_c(\theta))=E_c(\theta)\).

Source: derived here from original projection retention. -/
theorem extractedShapeCoefficientFamily_projection (c : ComplexShape ι)
    (θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) :
    extractedShapeCoefficientFamily c (shapeCoefficientProjection c θ) =
      extractedShapeCoefficientFamily c θ := by
  apply Subtype.ext
  funext i
  exact shapeCoefficientProjection_retains c θ i

/-- Let independently universe-indexed `C,D` have zero morphisms and `F,G` preserve zero.
For any shape `c`, the actual compatible families are equivalent to the projection fixed
points: \(\{a\mid\text{edge agreement}\}\cong\{\theta\mid\pi_c(\theta)=\theta\}\).
The forward map is actual reconstruction and the inverse is actual extraction. This
equivalence includes loop shapes; no full-transformation reconstruction is asserted there.

Source: constructed here from the actual section/retraction and projection equations. -/
def shapeCoefficientFixedPointEquiv (c : ComplexShape ι) :
    {a : ι → (F ⟶ G) // ∀ i j, c.Rel i j → a i = a j} ≃
      {θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c //
        shapeCoefficientProjection c θ = θ} where
  toFun a := ⟨mapHomologicalComplexFamily c a.val a.property,
    shapeCoefficientProjection_family c a.val a.property⟩
  invFun θ := extractedShapeCoefficientFamily c θ.val
  left_inv a := extractedShapeCoefficientFamily_reconstruct c a
  right_inv θ := by
    apply Subtype.ext
    exact θ.property

/-- In independently universe-indexed zero-morphism categories with zero-preserving
`F,G`, let `c` be any shape and `f : Nat(H_F,H_G) → X` an actual function to a type `X`.
Its universal coefficient factorization is exact:
\((\exists!g,\;g\circ E_c=f)\Longleftrightarrow\forall\theta,\;f(\pi_c(\theta))=f(\theta)\).
Reconstruction provides the factor `g(a)=f(A_a)`; extraction after reconstruction proves
uniqueness. No desired factorization or coefficient equivalence is supplied as an input.

Source: derived here from the actual extraction/reconstruction equations. -/
theorem shapeCoefficientFactorization_iff (c : ComplexShape ι) {X : Type uX}
    (f : (F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) → X) :
    (∃! g : {a : ι → (F ⟶ G) // ∀ i j, c.Rel i j → a i = a j} → X,
      ∀ θ, g (extractedShapeCoefficientFamily c θ) = f θ) ↔
      ∀ θ, f (shapeCoefficientProjection c θ) = f θ := by
  constructor
  · rintro ⟨g, hg, huniq⟩ θ
    calc
      f (shapeCoefficientProjection c θ) =
          g (extractedShapeCoefficientFamily c (shapeCoefficientProjection c θ)) :=
        (hg (shapeCoefficientProjection c θ)).symm
      _ = g (extractedShapeCoefficientFamily c θ) :=
        congrArg g (extractedShapeCoefficientFamily_projection c θ)
      _ = f θ := hg θ
  · intro hf
    let g : {a : ι → (F ⟶ G) // ∀ i j, c.Rel i j → a i = a j} → X :=
      fun a => f (mapHomologicalComplexFamily c a.val a.property)
    refine ⟨g, ?_, ?_⟩
    · intro θ
      change f (shapeCoefficientProjection c θ) = f θ
      exact hf θ
    · intro g' hg'
      funext a
      have h := hg' (mapHomologicalComplexFamily c a.val a.property)
      rw [extractedShapeCoefficientFamily_reconstruct] at h
      exact h

end General

/-- In `C = ModuleCat.{0} ℤ`, for the actual singleton-loop shape and identity reader,
this actual function evaluates a coefficient on the square-zero complex `M = ℤ × ℤ`,
`N(x,y)=(y,0)`, then takes the first coordinate of its value at `(0,1)`.
It distinguishes differential-dependent information from the original coefficient part.

Source: constructed here from the actual nilpotent integer-loop complex. -/
def integerLoopDifferentialReadout :
    ((𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex ComplexShape.singletonLoopCoefficientShape ⟶
      (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex ComplexShape.singletonLoopCoefficientShape) → ℤ :=
  fun θ => (((θ.app integerNilpotentLoopComplex).f ()).hom (0, 1)).1

/-- For the actual integer singleton-loop reader, the original differential readout cannot
factor through extracted compatible coefficients:
\(\neg\exists g,\;g\circ E_{loop}=\mathrm{integerLoopDifferentialReadout}\).
The differential coefficient and zero have equal extracted families, but their actual
nilpotent-complex values are respectively `1` and `0`.

Source: derived here from actual loop projection and nilpotent integer evaluation. -/
theorem integerLoopDifferentialReadout_not_factor :
    ¬ ∃ g : {a : Unit → ((𝟭 (ModuleCat.{0} ℤ)) ⟶ (𝟭 (ModuleCat.{0} ℤ))) //
        ∀ i j, ComplexShape.singletonLoopCoefficientShape.Rel i j → a i = a j} → ℤ,
      ∀ θ, g (extractedShapeCoefficientFamily ComplexShape.singletonLoopCoefficientShape θ) =
        integerLoopDifferentialReadout θ := by
  rintro ⟨g, hg⟩
  let D := loopDifferentialCoefficient (C := ModuleCat.{0} ℤ)
  have hfamily : extractedShapeCoefficientFamily ComplexShape.singletonLoopCoefficientShape D =
      extractedShapeCoefficientFamily ComplexShape.singletonLoopCoefficientShape
        (0 : (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex ComplexShape.singletonLoopCoefficientShape ⟶
          (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex ComplexShape.singletonLoopCoefficientShape) := by
    calc
      extractedShapeCoefficientFamily ComplexShape.singletonLoopCoefficientShape D =
          extractedShapeCoefficientFamily ComplexShape.singletonLoopCoefficientShape
            (shapeCoefficientProjection ComplexShape.singletonLoopCoefficientShape D) :=
        (extractedShapeCoefficientFamily_projection ComplexShape.singletonLoopCoefficientShape D).symm
      _ = _ := congrArg (fun θ => extractedShapeCoefficientFamily ComplexShape.singletonLoopCoefficientShape θ)
        shapeCoefficientProjection_loopDifferential
  have hOne : (1 : ℤ) = 0 := by
    calc
      (1 : ℤ) = integerLoopDifferentialReadout D := rfl
      _ = g (extractedShapeCoefficientFamily ComplexShape.singletonLoopCoefficientShape D) := (hg D).symm
      _ = g (extractedShapeCoefficientFamily ComplexShape.singletonLoopCoefficientShape 0) := congrArg g hfamily
      _ = integerLoopDifferentialReadout 0 := hg 0
      _ = 0 := rfl
  exact (one_ne_zero : (1 : ℤ) ≠ 0) hOne

end CategoryTheory.NatTrans
