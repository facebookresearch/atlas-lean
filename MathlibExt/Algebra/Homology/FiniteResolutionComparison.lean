/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Homology.FiniteResolution
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# Augmented comparisons of finite resolutions

Let P be preadditive, A abelian and i : P → A additive. A morphism between finite resolutions
over f : X₁ → X₂ is a chain map of resolving complexes whose image under i commutes with the
augmentations. These morphisms have identity and composition operations.

If i is fully faithful and the mapped terms of the chosen resolutions are
projective, native projective-resolution comparisons in A return augmented
comparisons in P. Two such finite resolutions of one object have
homotopy-equivalent resolving complexes. No projectivity of unrelated source
objects is required.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory

universe vP uP vA uA

namespace CategoryTheory.Abelian.FiniteResolution

variable {P : Type uP} [Category.{vP} P] [Preadditive P]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable {i : P ⥤ A} [i.Additive]

/-- Let P be preadditive, A abelian and i : P → A additive. Let R₁,R₂ be finite resolutions of X₁,X₂
in A, by nonnegative complexes in P, and f : X₁ → X₂. A comparison over f is a chain map φ :
R₁.complex → R₂.complex whose image under i commutes with the augmentations: ε₂ ∘ i(φ)=f[0] ∘
ε₁. -/
structure Hom {X₁ X₂ : A}
    (R₁ : FiniteResolution i X₁) (R₂ : FiniteResolution i X₂)
    (f : X₁ ⟶ X₂) where
  /-- Let P be preadditive, A abelian and i : P → A additive. For finite resolutions R₁, R₂
  over f : X₁ → X₂, the comparison's chain map is R₁.complex → R₂.complex in the resolving
  category P. -/
  map : R₁.complex ⟶ R₂.complex
  /-- Let P be preadditive, A abelian and i : P → A additive. An augmented comparison φ
  over f : X₁ → X₂ satisfies ε₂ ∘ i(φ) = f[0] ∘ ε₁ on the mapped resolution complexes. -/
  augmentation_comm :
    (i.mapHomologicalComplex (ComplexShape.down ℕ)).map map ≫
        R₂.augmentation =
      R₁.augmentation ≫ (ChainComplex.single₀ A).map f

namespace Hom

variable {X₁ X₂ X₃ : A}
variable {R₁ : FiniteResolution i X₁} {R₂ : FiniteResolution i X₂}
variable {R₃ : FiniteResolution i X₃}
variable {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}

/-- Let P be preadditive, A abelian and i : P → A additive. For a finite resolution R of X, the
identity comparison over id_X has chain map id_{R.complex} and the identity augmentation square. -/
def id (R : FiniteResolution i X₁) : Hom R R (𝟙 X₁) where
  map := 𝟙 R.complex
  augmentation_comm := by simp

/-- Let P be preadditive, A abelian and i : P → A additive. Let R₁,R₂ be finite resolutions of X₁,X₂
in A, by nonnegative complexes in P, and f : X₁ → X₂. For a third resolution R₃ of X₃ and g : X₂
→ X₃, comparisons φ : R₁ → R₂ over f and ψ : R₂ → R₃ over g compose to a comparison over g ∘ f,
with chain map ψ ∘ φ. -/
def comp (φ : Hom R₁ R₂ f) (ψ : Hom R₂ R₃ g) :
    Hom R₁ R₃ (f ≫ g) where
  map := φ.map ≫ ψ.map
  augmentation_comm := by
    simp only [Functor.map_comp]
    rw [Category.assoc, ψ.augmentation_comm]
    rw [← Category.assoc, φ.augmentation_comm]
    rw [Category.assoc, ← Functor.map_comp]

end Hom

/-- Let P be preadditive, A abelian and i : P → A additive. Let R be a finite resolution of X and
assume each mapped term i(R.complex.X n) is projective. Then i(R.complex),
with its original augmentation, is a projective resolution of X in A. -/
noncomputable def toProjectiveResolution {X : A}
    (R : FiniteResolution i X)
    (hproj : ∀ n : ℕ, Projective (i.obj (R.complex.X n))) :
    ProjectiveResolution X where
  complex := R.mappedComplex
  projective := hproj
  π := R.augmentation
  quasiIso := R.quasiIso

/-- Let P be preadditive, A abelian and i : P → A additive. Let R₁,R₂ be finite resolutions of X₁,X₂
in A, by nonnegative complexes in P, and f : X₁ → X₂. Assume i is fully faithful
and each mapped term of R₁ and R₂ is projective. A native projective-resolution
lift returns an augmented comparison R₁ → R₂ over f in P. -/
noncomputable def comparisonHom [i.Full] [i.Faithful]
    {X₁ X₂ : A} (R₁ : FiniteResolution i X₁)
    (R₂ : FiniteResolution i X₂) (f : X₁ ⟶ X₂)
    (hproj₁ : ∀ n : ℕ, Projective (i.obj (R₁.complex.X n)))
    (hproj₂ : ∀ n : ℕ, Projective (i.obj (R₂.complex.X n))) : Hom R₁ R₂ f := by
  let F := i.mapHomologicalComplex (ComplexShape.down ℕ)
  let Q₁ := R₁.toProjectiveResolution hproj₁
  let Q₂ := R₂.toProjectiveResolution hproj₂
  let φ : R₁.complex ⟶ R₂.complex :=
    F.preimage (ProjectiveResolution.lift f Q₁ Q₂)
  have hφ : F.map φ = ProjectiveResolution.lift f Q₁ Q₂ :=
    F.map_preimage _
  refine { map := φ, augmentation_comm := ?_ }
  change F.map φ ≫ R₂.augmentation = _
  rw [hφ]
  exact ProjectiveResolution.lift_commutes f Q₁ Q₂

/-- Let P be preadditive, A abelian and i : P → A additive fully faithful.
For chosen finite resolutions R₁,R₂ of the same object X, if every mapped term is projective,
their nonnegative resolving complexes are homotopy-equivalent in P. -/
noncomputable def comparisonHomotopyEquiv [i.Full] [i.Faithful]
    {X : A} (R₁ R₂ : FiniteResolution i X)
    (hproj₁ : ∀ n : ℕ, Projective (i.obj (R₁.complex.X n)))
    (hproj₂ : ∀ n : ℕ, Projective (i.obj (R₂.complex.X n))) :
    HomotopyEquiv R₁.complex R₂.complex := by
  let F := i.mapHomologicalComplex (ComplexShape.down ℕ)
  let Q₁ := R₁.toProjectiveResolution hproj₁
  let Q₂ := R₂.toProjectiveResolution hproj₂
  let eA : HomotopyEquiv (F.obj R₁.complex) (F.obj R₂.complex) :=
    ProjectiveResolution.homotopyEquiv Q₁ Q₂
  let hom : R₁.complex ⟶ R₂.complex := F.preimage eA.hom
  let inv : R₂.complex ⟶ R₁.complex := F.preimage eA.inv
  refine
    { hom := hom
      inv := inv
      homotopyHomInvId := ?_
      homotopyInvHomId := ?_ }
  · apply i.preimageHomotopy
    simpa [F, hom, inv] using eA.homotopyHomInvId
  · apply i.preimageHomotopy
    simpa [F, hom, inv] using eA.homotopyInvHomId


/-- If every object of the resolving category maps to a projective object, its
restriction to the terms of a chosen finite resolution gives a projective resolution. -/
noncomputable abbrev toProjectiveResolutionOfProjectiveObjects {X : A}
    (R : FiniteResolution i X) (hproj : ∀ P₀ : P, Projective (i.obj P₀)) :
    ProjectiveResolution X :=
  R.toProjectiveResolution (fun n => hproj (R.complex.X n))

/-- Projectivity of all mapped resolving objects specializes the general comparison
that requires projectivity only on the source and target resolution terms. -/
noncomputable abbrev comparisonHomOfProjectiveObjects [i.Full] [i.Faithful]
    {X₁ X₂ : A} (R₁ : FiniteResolution i X₁) (R₂ : FiniteResolution i X₂)
    (f : X₁ ⟶ X₂) (hproj : ∀ P₀ : P, Projective (i.obj P₀)) : Hom R₁ R₂ f :=
  comparisonHom R₁ R₂ f (fun n => hproj (R₁.complex.X n))
    (fun n => hproj (R₂.complex.X n))

end CategoryTheory.Abelian.FiniteResolution

end
