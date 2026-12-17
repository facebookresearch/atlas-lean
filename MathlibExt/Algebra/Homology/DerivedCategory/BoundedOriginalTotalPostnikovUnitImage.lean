/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedOriginalMappedProductTotalUnit
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedFinitePostnikovFiltration

/-!
# Finite Postnikov cuts on original bounded total homology

Let $M$ be an original integer double complex in $C^{\mathrm{op}}$, zero below
resolution degree zero and below input degree $b$. Its recorded augmented
homology resolutions and injective unop cells compute $R^+F(Q_CK)$ for an additive
functor $F:C\to D$. Here $K$ is the bounded cochain complex with underlying
complex $A^{\mathrm{unop}}$, and $Q_CK$ is its actual derived-category image.
Transport the existing finite Postnikov image filtration
through that computed comparison to the ordinary homology of the same mapped
total. Every filtration step is retained, and the original augmentation has the
same image as the actual native derived unit.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe uC vC wC uD vD wD

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [EnoughInjectives C] [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
variable (F : C ⥤ D) [F.Additive]
variable (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
  (bound : ℤ) (hbelow : ∀ p q : ℤ, p < bound → IsZero ((M.X p).X q))
  (A : ChainComplex Cᵒᵖ ℤ) (hA : ∀ i : ℤ, i < bound → IsZero (A.X i))
  (α : M.flip.X 0 ⟶ A) (w : M.flip.d 1 0 ≫ α = 0)

local notation "H" q =>
  ((homologyFunctor Cᵒᵖ (.down ℤ) q).mapHomologicalComplex (.down ℤ)).obj M.flip
local notation "B" q => (ComplexShape.embeddingDownNatToInt.restrictionFunctor Cᵒᵖ).obj (H q)

variable (R : ∀ q : ℤ, ProjectiveResolution (A.homology q))
  (hR : ∀ q : ℤ, (R q).complex = B q)
  (π : ∀ q : ℤ, B q ⟶ (ChainComplex.single₀ Cᵒᵖ).obj (A.homology q))
  (hπ : ∀ q : ℤ, hR q ▸ (R q).π = π q)
  (hzero : ∀ q : ℤ, (π q).f 0 = homologyMap α q)
  (hI : ∀ p q : ℤ, Injective (unop ((M.X p).X q)))

local notation "K" => boundedOriginalProductTotalInputPlus bound A hA
local notation "JD" => boundedOriginalProductTotalPlus (mappedOriginalBicomplex F M)
  (mappedOriginalBicomplex_negative F M hneg) bound
  (mappedOriginalBicomplex_below F M bound hbelow)
local notation "hF" n => boundedOriginalMappedProductTotalRightDerivedPlusHomologyIso
  F M hneg bound hbelow A hA α w R hR π hπ hzero hI n
local notation "uF" => boundedOriginalMappedProductTotalAugmentation
  F M hneg bound hbelow A hA α w
local notation "QC" => (DerivedCategory.Plus.Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C)
local notation "PF" n a l => F.nativeRightDerivedFinitePostnikovFiltration (QC.obj K) n a l

/-- **Finite Postnikov filtration on the original mapped total.** For the
categories, functor, support, augmentation and recorded resolutions above, let
$e_n:H^n(\operatorname{Tot}(F^{\mathrm{op}}M)^{\mathrm{unop}})\cong H^n(R^+F(Q_CK))$
be the computed comparison. Postcompose each original finite Postnikov image
inclusion by $e_n^{-1}$, retaining its source and every index transition.
Here $K=A^{\mathrm{unop}}$ with its given lower bound, and $Q_CK$ denotes its
actual derived-category image.

Source: derived here. -/
def boundedOriginalTotalFinitePostnikovFiltration (n a : ℤ) (l : ℕ) :
    FilteredObject D (Fin (l + 1)) where
  X := JD.obj.homology n
  filtration.toMonoOver := (PF n a l).filtration.toMonoOver ⋙ MonoOver.map (hF n).inv

/-- **Actual ordinary total target.** Under the preceding hypotheses, the
underlying object of the transported filtration is precisely the ordinary
homology of the original mapped total, not a separately chosen target.

Source: derived here. -/
@[simp]
lemma boundedOriginalTotalFinitePostnikovFiltration_X (n a : ℤ) (l : ℕ) :
    (boundedOriginalTotalFinitePostnikovFiltration
      F M hneg bound hbelow A hA α w R hR π hπ hzero hI n a l).X =
      JD.obj.homology n := rfl

/-- **Unchanged finite image domains.** Every transported step has exactly the
source of the existing finite Postnikov inclusion at the same integer cut.

Source: derived here. -/
@[simp]
lemma boundedOriginalTotalFinitePostnikovFiltration_obj (n a : ℤ) (l : ℕ)
    (i : Fin (l + 1)) :
    (boundedOriginalTotalFinitePostnikovFiltration
      F M hneg bound hbelow A hA α w R hR π hπ hzero hI n a l).filtration.obj i =
      (PF n a l).filtration.obj i := rfl

/-- **Original finite inclusion with the computed inverse.** If $j_i$ is the
existing finite Postnikov inclusion, the ordinary-total inclusion is
$e_n^{-1}\circ j_i$, in categorical composition order $j_i\gg e_n^{-1}$.

Source: derived here. -/
@[simp]
lemma boundedOriginalTotalFinitePostnikovFiltration_ι (n a : ℤ) (l : ℕ)
    (i : Fin (l + 1)) :
    (boundedOriginalTotalFinitePostnikovFiltration
      F M hneg bound hbelow A hA α w R hR π hπ hzero hI n a l).filtration.ι.app i =
      (PF n a l).filtration.ι.app i ≫ (hF n).inv := rfl

/-- **Computed finite filtered comparison.** The actual homology comparison
$e_n$ gives an isomorphism of filtered objects with identity maps on every step.
Its underlying map is the already computed original-total comparison.

Source: derived here. -/
def boundedOriginalTotalFinitePostnikovIso (n a : ℤ) (l : ℕ) :
    boundedOriginalTotalFinitePostnikovFiltration
      F M hneg bound hbelow A hA α w R hR π hπ hzero hI n a l ≅ PF n a l :=
  FilteredObject.isoMk (hF n) (fun _ => Iso.refl _) (fun i => by
    simp only [boundedOriginalTotalFinitePostnikovFiltration_ι, Iso.refl_hom,
      Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- **Full finite last cut.** With $n<a+l$, the final transported inclusion is
an isomorphism onto the actual ordinary mapped-total homology. This uses the
native finite Postnikov support result and the computed inverse $e_n^{-1}$.

Source: derived here. -/
lemma boundedOriginalTotalFinitePostnikovFiltration_top_isIso
    (n a : ℤ) (l : ℕ) (hn : n < a + l) :
    IsIso ((boundedOriginalTotalFinitePostnikovFiltration
      F M hneg bound hbelow A hA α w R hR π hπ hzero hI n a l).filtration.ι.app
        (⊤ : Fin (l + 1))) := by
  rw [boundedOriginalTotalFinitePostnikovFiltration_ι]
  letI := F.nativeRightDerivedFinitePostnikovFiltration_top_isIso (QC.obj K) n a l hn
  infer_instance

/-- **Finite colimit on the original mapped total.** If $n<a+l$, the full last
cut exhibits ordinary total homology as the colimit of the same finite image
sources. No spectral-sequence convergence result is an input.

Source: derived here. -/
def boundedOriginalTotalFinitePostnikovIsColimit
    (n a : ℤ) (l : ℕ) (hn : n < a + l) :
    IsColimit (Filtration.fullTopCocone
      (boundedOriginalTotalFinitePostnikovFiltration
        F M hneg bound hbelow A hA α w R hR π hπ hzero hI n a l).filtration) := by
  letI := boundedOriginalTotalFinitePostnikovFiltration_top_isIso
    F M hneg bound hbelow A hA α w R hR π hπ hzero hI n a l hn
  exact Filtration.fullTopCoconeIsColimit _

/-- **Original augmentation image equals the native unit image.** For each
integer $n$, apply the image functor to the actual commuting square with
identity on $H^n(F(K))$ and computed $e_n$ on the targets. This compares the image
of the original mapped augmentation with the image of the native derived unit;
the square is proved by the existing original augmentation-unit equality.

Source: derived here. -/
def boundedOriginalTotalAugmentationImageIso (n : ℤ) :
    image (homologyMap uF.hom n) ≅ image (F.rightDerivedPlusCohomologyUnit K n) :=
  (im D).mapIso (Arrow.isoMk (Iso.refl _) (hF n) (by
    simpa only [Iso.refl_hom, Category.id_comp] using
      (boundedOriginalMappedProductTotalRightDerivedPlusHomologyIso_unit
        F M hneg bound hbelow A hA α w R hR π hπ hzero hI n).symm))

end HomologicalComplex₂
