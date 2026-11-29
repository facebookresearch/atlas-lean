/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monad.AdjunctionInjectiveCoresolution
public import MathlibExt.CategoryTheory.Monad.CoresolutionOppositeComparison

/-!
# Normalized injective resolutions from actual adjunction coefficient inputs

Let F : C ⥤ D be an additive, homology-preserving, conservative left adjoint to R between
abelian categories. For the induced monad T, injectivity of each actual coefficient
F(T^n(M)) makes the raw monad coresolution term R(F(T^n(M))) injective. The same adjunction
provides its after-F extra codegeneracy through the native opposite adjunction.

These inputs construct the actual normalized injective resolution of M. No injectivity of M,
splitting in C, extra-degeneracy certificate, or augmentation quasi-isomorphism is an input.
The normalized complex and point coaugmentation retain the original monad coresolution.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite

universe uC vC uD vD

namespace CategoryTheory.Monad

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F : C ⥤ D} {R : D ⥤ C}

/-- The actual normalized coresolution functor, retaining every original cosimplicial map. -/
def normalizedCoresolutionFunctor (adj : F ⊣ R) : C ⥤ CochainComplex C ℕ :=
  coresolutionAugmentedFunctor adj.toMonad ⋙
    CosimplicialObject.Augmented.drop ⋙ normalizedCofaceMapComplex C

/-- The canonical point identification uses the original coresolution point equality. -/
def coresolutionPointIso (adj : F ⊣ R) (M : C) :
    (coresolutionAugmented adj.toMonad M).left ≅ M :=
  eqToIso (coresolutionAugmented_point adj.toMonad M)

/-- The actual normalized coaugmentation on M uses only the given point identification. -/
def normalizedCoresolutionCoaugmentation (adj : F ⊣ R) (M : C) :
    (CochainComplex.single₀ C).obj M ⟶ (normalizedCoresolutionFunctor adj).obj M :=
  (CochainComplex.single₀ C).map (coresolutionPointIso adj M).inv ≫
    NormalizedCoaugmentation.coaugmentation (coresolutionAugmented adj.toMonad M)

variable [F.Additive] [F.PreservesHomology] [F.ReflectsIsomorphisms]

/-- The actual injective resolution is built from coefficient injectivity and the same
adjunction. Native exactness supplies mono preservation; native adjunction transport supplies
raw injectivity, and the opposite bar supplies the actual codegeneracy after F. -/
def adjunctionNormalizedInjectiveResolution (adj : F ⊣ R) (M : C)
    (hD : ∀ n : ℕ, Injective (F.obj ((monadPow adj.toMonad n).obj M))) :
    InjectiveResolution M := by
  letI : PreservesFiniteLimits F := F.preservesFiniteLimits_of_preservesHomology
  letI : F.PreservesMonomorphisms := inferInstance
  let P := coresolutionAugmented adj.toMonad M
  let I : InjectiveResolution P.left :=
    CosimplicialObject.Augmented.normalizedInjectiveResolution F P
      (adjunctionCoresolution_raw_injective adj M hD)
      (adjunctionCoresolutionExtraCodegeneracy adj M)
  refine
    { cocomplex := I.cocomplex
      injective := I.injective
      hasHomology := I.hasHomology
      ι := (CochainComplex.single₀ C).map (coresolutionPointIso adj M).inv ≫ I.ι
      quasiIso := ?_ }
  have hPoint : QuasiIso ((CochainComplex.single₀ C).map (coresolutionPointIso adj M).inv) :=
    quasiIso_of_isIso _
  exact quasiIso_comp ((CochainComplex.single₀ C).map (coresolutionPointIso adj M).inv) I.ι
    (hφ := hPoint) (hφ' := I.quasiIso)

/-- The resolution keeps the actual normalized coresolution complex. -/
@[simp]
theorem adjunctionNormalizedInjectiveResolution_cocomplex (adj : F ⊣ R) (M : C)
    (hD : ∀ n : ℕ, Injective (F.obj ((monadPow adj.toMonad n).obj M))) :
    (adjunctionNormalizedInjectiveResolution adj M hD).cocomplex =
      (normalizedCoresolutionFunctor adj).obj M := rfl

/-- Its coaugmentation is the original point-normalized coresolution coaugmentation. -/
@[simp]
theorem adjunctionNormalizedInjectiveResolution_ι (adj : F ⊣ R) (M : C)
    (hD : ∀ n : ℕ, Injective (F.obj ((monadPow adj.toMonad n).obj M))) :
    (adjunctionNormalizedInjectiveResolution adj M hD).ι =
      normalizedCoresolutionCoaugmentation adj M := rfl

end CategoryTheory.Monad

end
