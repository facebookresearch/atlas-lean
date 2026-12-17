/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckE2Identification
import Mathlib.Tactic

/-!
# Truncation edge sequences for bounded-below right derivation

For a nonnegative bounded-below derived object `A`, the truncation interval below
degree one computes `RⁿG(H⁰ A)`. The native spectral-object sequence therefore
gives an exact sequence

`RⁿG(H⁰ A) ⟶ Hⁿ(RG A) ⟶ Hⁿ(RG τ≥1 A) ⟶ Rⁿ⁺¹G(H⁰ A) ⟶ Hⁿ⁺¹(RG A)`.

The intermediate term retains the higher truncation. All maps come from the
standard t-structure and the bounded-below right-derived functor.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Functor

variable {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
variable [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives D]
variable (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]

local notation "f₀" => (homOfLE (show (⊥ : EInt) ≤ ((1 : ℤ) : EInt) from bot_le))
local notation "g₀" => (homOfLE (show ((1 : ℤ) : EInt) ≤ ⊤ from le_top))
local notation "fg₀" => (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))
local notation "hfg₀" => (Subsingleton.elim (f₀ ≫ g₀) fg₀)

/-- The bottom truncation interval computes the ordinary derived functor of `H⁰ A`. -/
def grothendieckRowZeroIntervalIso (A : DerivedCategory.Plus D) [A.IsGE 0] (n : ℕ) :
    ((grothendieckSpectralObject G A).H (n : ℤ)).obj (mk₁ f₀) ≅
      (G.rightDerived n).obj ((DerivedCategory.Plus.homologyFunctor D 0).obj A) := by
  let t := DerivedCategory.Plus.TStructure.t (C := D)
  haveI : t.IsGE ((t.truncLT 1).obj A) 0 := inferInstance
  let e := asIso ((t.truncGEπ 0).app ((t.truncLT 1).obj A))
  refine grothendieckSpectralObjectIntervalIso G A n ⊥ 1 bot_le ≪≫
    (DerivedCategory.Plus.homologyFunctor E (n : ℤ)).mapIso
      (G.rightDerivedFunctorPlus.mapIso e) ≪≫ ?_
  simpa only [add_zero] using grothendieckIntervalRightDerivedIso G A n 0

/-- The higher-truncation term in the edge sequence. -/
def grothendieckEdgeTail (A : DerivedCategory.Plus D) (n : ℕ) : E :=
  ((grothendieckSpectralObject G A).H (n : ℤ)).obj (mk₁ g₀)

/-- The tail term is the hyperderived homology of the original higher truncation. -/
def grothendieckEdgeTailIso (A : DerivedCategory.Plus D) (n : ℕ) :
    grothendieckEdgeTail G A n ≅
      (DerivedCategory.Plus.homologyFunctor E (n : ℤ)).obj
        (G.rightDerivedFunctorPlus.obj
          (((DerivedCategory.Plus.TStructure.t (C := D)).truncGE 1).obj A)) :=
  grothendieckSpectralObjectIntervalIso G A n 1 ⊤ le_top

/-- The edge map from the ordinary derived functor of the bottom cohomology. -/
def grothendieckEdge (A : DerivedCategory.Plus D) [A.IsGE 0] (n : ℕ) :
    (G.rightDerived n).obj ((DerivedCategory.Plus.homologyFunctor D 0).obj A) ⟶
      (DerivedCategory.Plus.homologyFunctor E (n : ℤ)).obj
        (G.rightDerivedFunctorPlus.obj A) :=
  (grothendieckRowZeroIntervalIso G A n).inv ≫
    ((grothendieckSpectralObject G A).H (n : ℤ)).map
      (twoδ₂Toδ₁ f₀ g₀ fg₀ hfg₀) ≫
    (grothendieckSpectralObjectIntervalIso G A n ⊥ ⊤ bot_le).hom

/-- The projection from total hyperderived homology to the higher-truncation term. -/
def grothendieckTailProjection (A : DerivedCategory.Plus D) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor E (n : ℤ)).obj
        (G.rightDerivedFunctorPlus.obj A) ⟶ grothendieckEdgeTail G A n :=
  (grothendieckSpectralObjectIntervalIso G A n ⊥ ⊤ bot_le).inv ≫
    ((grothendieckSpectralObject G A).H (n : ℤ)).map
      (twoδ₁Toδ₀ f₀ g₀ fg₀ hfg₀)

/-- The connecting map from the higher truncation to the next bottom-row term. -/
def grothendieckTransgression (A : DerivedCategory.Plus D) [A.IsGE 0] (n : ℕ) :
    grothendieckEdgeTail G A n ⟶
      (G.rightDerived (n + 1)).obj ((DerivedCategory.Plus.homologyFunctor D 0).obj A) :=
  (grothendieckSpectralObject G A).δ f₀ g₀ (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega) ≫
    (grothendieckRowZeroIntervalIso G A (n + 1)).hom

/-- Successive maps from the bottom row through total homology compose to zero. -/
theorem grothendieckEdge_tailProjection (A : DerivedCategory.Plus D) [A.IsGE 0] (n : ℕ) :
    grothendieckEdge G A n ≫ grothendieckTailProjection G A n = 0 := by
  simp only [grothendieckEdge, grothendieckTailProjection, Category.assoc,
    Iso.hom_inv_id_assoc, Abelian.SpectralObject.zero₂, comp_zero, zero_comp]

/-- The total-to-tail projection is killed by the connecting map. -/
theorem grothendieckTailProjection_transgression
    (A : DerivedCategory.Plus D) [A.IsGE 0] (n : ℕ) :
    grothendieckTailProjection G A n ≫ grothendieckTransgression G A n = 0 := by
  simp only [grothendieckTailProjection, grothendieckTransgression, Category.assoc,
    Abelian.SpectralObject.zero₃_assoc, comp_zero]

/-- The connecting map is killed by the next edge map. -/
theorem grothendieckTransgression_edge (A : DerivedCategory.Plus D) [A.IsGE 0] (n : ℕ) :
    grothendieckTransgression G A n ≫ grothendieckEdge G A (n + 1) = 0 := by
  simp only [grothendieckTransgression, grothendieckEdge, Category.assoc,
    Iso.hom_inv_id_assoc, Abelian.SpectralObject.zero₁_assoc, comp_zero, zero_comp]

/-- The first two arrows of the edge sequence. -/
def grothendieckEdgeShortComplex (A : DerivedCategory.Plus D) [A.IsGE 0] (n : ℕ) :
    ShortComplex E :=
  ShortComplex.mk (grothendieckEdge G A n) (grothendieckTailProjection G A n)
    (grothendieckEdge_tailProjection G A n)

/-- The middle two arrows of the edge sequence. -/
def grothendieckTransgressionShortComplex
    (A : DerivedCategory.Plus D) [A.IsGE 0] (n : ℕ) : ShortComplex E :=
  ShortComplex.mk (grothendieckTailProjection G A n) (grothendieckTransgression G A n)
    (grothendieckTailProjection_transgression G A n)

/-- The last two arrows of the edge sequence. -/
def grothendieckNextEdgeShortComplex
    (A : DerivedCategory.Plus D) [A.IsGE 0] (n : ℕ) : ShortComplex E :=
  ShortComplex.mk (grothendieckTransgression G A n) (grothendieckEdge G A (n + 1))
    (grothendieckTransgression_edge G A n)

/-- Exactness at total hyperderived homology. -/
theorem grothendieckEdgeShortComplex_exact
    (A : DerivedCategory.Plus D) [A.IsGE 0] (n : ℕ) :
    (grothendieckEdgeShortComplex G A n).Exact := by
  let S := grothendieckSpectralObject G A
  let e : S.sc₂ f₀ g₀ fg₀ hfg₀ (n : ℤ) ≅ grothendieckEdgeShortComplex G A n :=
    ShortComplex.isoMk (grothendieckRowZeroIntervalIso G A n)
      (grothendieckSpectralObjectIntervalIso G A n ⊥ ⊤ bot_le) (Iso.refl _)
      (by simp [grothendieckEdgeShortComplex, grothendieckEdge,
        Abelian.SpectralObject.sc₂, Category.assoc])
      (by simp [grothendieckEdgeShortComplex, grothendieckTailProjection,
        Abelian.SpectralObject.sc₂, Category.assoc])
  exact ShortComplex.exact_of_iso e (S.exact₂ f₀ g₀ fg₀ hfg₀ (n : ℤ))

/-- Exactness at the higher-truncation term. -/
theorem grothendieckTransgressionShortComplex_exact
    (A : DerivedCategory.Plus D) [A.IsGE 0] (n : ℕ) :
    (grothendieckTransgressionShortComplex G A n).Exact := by
  let S := grothendieckSpectralObject G A
  let e : S.sc₃ f₀ g₀ fg₀ hfg₀ (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega) ≅
      grothendieckTransgressionShortComplex G A n :=
    ShortComplex.isoMk (grothendieckSpectralObjectIntervalIso G A n ⊥ ⊤ bot_le)
      (Iso.refl _) (grothendieckRowZeroIntervalIso G A (n + 1))
      (by simp [grothendieckTransgressionShortComplex, grothendieckTailProjection,
        Abelian.SpectralObject.sc₃, Category.assoc])
      (by simp [grothendieckTransgressionShortComplex, grothendieckTransgression,
        Abelian.SpectralObject.sc₃, Category.assoc])
  exact ShortComplex.exact_of_iso e
    (S.exact₃ f₀ g₀ fg₀ hfg₀ (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega))

/-- Exactness at the next ordinary bottom-row term. -/
theorem grothendieckNextEdgeShortComplex_exact
    (A : DerivedCategory.Plus D) [A.IsGE 0] (n : ℕ) :
    (grothendieckNextEdgeShortComplex G A n).Exact := by
  let S := grothendieckSpectralObject G A
  let e : S.sc₁ f₀ g₀ fg₀ hfg₀ (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega) ≅
      grothendieckNextEdgeShortComplex G A n :=
    ShortComplex.isoMk (Iso.refl _) (grothendieckRowZeroIntervalIso G A (n + 1))
      (grothendieckSpectralObjectIntervalIso G A (n + 1) ⊥ ⊤ bot_le)
      (by simp [grothendieckNextEdgeShortComplex, grothendieckTransgression,
        Abelian.SpectralObject.sc₁, Category.assoc])
      (by simp [grothendieckNextEdgeShortComplex, grothendieckEdge,
        Abelian.SpectralObject.sc₁, Category.assoc])
  exact ShortComplex.exact_of_iso e
    (S.exact₁ f₀ g₀ fg₀ hfg₀ (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega))

/-- The five-term truncation edge sequence, with its higher-truncation term retained. -/
def grothendieckEdgeSequence (A : DerivedCategory.Plus D) [A.IsGE 0] (n : ℕ) :
    ComposableArrows E 4 :=
  mk₄ (grothendieckEdge G A n) (grothendieckTailProjection G A n)
    (grothendieckTransgression G A n) (grothendieckEdge G A (n + 1))

/-- The native interval exactness makes the normalized five-term edge sequence exact. -/
theorem grothendieckEdgeSequence_exact (A : DerivedCategory.Plus D) [A.IsGE 0] (n : ℕ) :
    (grothendieckEdgeSequence G A n).Exact := by
  exact exact_of_δ₀ (grothendieckEdgeShortComplex_exact G A n).exact_toComposableArrows
    (exact_of_δ₀
      (grothendieckTransgressionShortComplex_exact G A n).exact_toComposableArrows
      (grothendieckNextEdgeShortComplex_exact G A n).exact_toComposableArrows)

end CategoryTheory.Functor
