/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FiniteColumnProductTotalDegreeComparison
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Cochain and homology comparisons for finite-column product totals

The degreewise chosen-product comparison commutes with the native total
horizontal and vertical differentials, retaining the first-coordinate sign.
It gives the target-postcomposition cochain isomorphism and its original
projection laws. Exact target functors then transport homology through the
native short-complex homology comparison, naturally in bicomplex maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uD vD uE vE

namespace HomologicalComplex₂

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]
  (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H]
  (hz : ∀ q r : ℤ, r < 0 → IsZero ((K.X q).X r))
  (b : ℤ) (hupper : ∀ q r : ℤ, b ≤ r → IsZero ((K.X q).X r))

local notation "KH" => H.op.mapBicomplexInt K
local instance : KH.HasTotal (.down ℤ) := hasTotal_map_of_finiteColumns K H hz b hupper

private theorem map_units_smul {X Y : D} (a : ℤˣ) (f : X ⟶ Y) :
    H.map (a • f) = a • H.map f := by
  change H.map (a.val • f) = a.val • H.map f
  simp only [Functor.map_zsmul]

private theorem comp_units_smul {X Y Z : E} (a : ℤˣ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ (a • g) = a • (f ≫ g) := by
  change f ≫ (a.val • g) = a.val • (f ≫ g)
  simp only [Preadditive.comp_zsmul]

/-- The native differential commutes with the comparison without changing its first-coordinate sign. -/
theorem finiteColumnTotalDegreeIso_comm (n : ℤ) :
    (finiteColumnTotalDegreeIso K H hz b hupper n).hom ≫
        KH.oppositeTotalComplex.d n (n + 1) =
      H.map (K.oppositeTotalComplex.d n (n + 1)) ≫
        (finiteColumnTotalDegreeIso K H hz b hupper (n + 1)).hom := by
  apply (KH.oppositeTotalPositiveFanIsLimit
    (fun q r hr => H.op.map_isZero (hz q r hr)) (n + 1)).hom_ext
  rintro ⟨p⟩
  have h : (n + 1 - (p : ℤ)) + (p : ℤ) = n + 1 := by omega
  simp only [Category.assoc]
  rw [finiteColumnTotalDegreeIso_projection, ← Functor.map_comp,
    K.oppositeTotal_d_projection _ _ n h, KH.oppositeTotal_d_projection _ _ n h]
  change _ ≫
      (KH.oppositeTotalProjection _ _ n (by omega) ≫ H.map _ +
        (ComplexShape.down ℤ).ε (n + 1 - (p : ℤ)) •
          (KH.oppositeTotalProjection _ _ n (by omega) ≫ H.map _)) = _
  simp only [Functor.map_add, map_units_smul, Functor.map_comp,
    Preadditive.comp_add, comp_units_smul, ← Category.assoc,
    finiteColumnTotalDegreeIso_projection]

/-- The original product total maps isomorphically to the native total after target postcomposition. -/
def finiteColumnProductTotalIso :
    (H.mapHomologicalComplex (.up ℤ)).obj K.oppositeTotalComplex ≅ KH.oppositeTotalComplex :=
  HomologicalComplex.Hom.isoOfComponents (finiteColumnTotalDegreeIso K H hz b hupper)
    (fun i j hij => by
      have h : i + 1 = j := hij
      subst j
      exact finiteColumnTotalDegreeIso_comm K H hz b hupper i)

/-- The cochain comparison reads the target functor's map of each original total projection. -/
@[reassoc]
theorem finiteColumnProductTotalIso_projection (q r n : ℤ) (h : q + r = n) :
    (finiteColumnProductTotalIso K H hz b hupper).hom.f n ≫
      KH.oppositeTotalProjection q r n h = H.map (K.oppositeTotalProjection q r n h) :=
  finiteColumnTotalDegreeIso_projection K H hz b hupper q r n h

section Naturality

variable (L : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [L.HasTotal (.down ℤ)]
  (hzL : ∀ q r : ℤ, r < 0 → IsZero ((L.X q).X r))
  (bL : ℤ) (hupperL : ∀ q r : ℤ, bL ≤ r → IsZero ((L.X q).X r))

local instance : (H.op.mapBicomplexInt L).HasTotal (.down ℤ) :=
  hasTotal_map_of_finiteColumns L H hzL bL hupperL

/-- Original bicomplex maps commute with the actual target cochain comparison. -/
@[reassoc]
theorem finiteColumnProductTotalIso_naturality (w : K ⟶ L) :
    (H.mapHomologicalComplex (.up ℤ)).map (oppositeTotalMap w) ≫
        (finiteColumnProductTotalIso K H hz b hupper).hom =
      (finiteColumnProductTotalIso L H hzL bL hupperL).hom ≫
        oppositeTotalMap (H.op.mapBicomplexIntFunctor.map w) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact finiteColumnTotalDegreeIso_naturality K H hz b hupper L hzL bL hupperL w n

end Naturality

variable [PreservesFiniteColimits H]

/-- Exact target postcomposition transports the homology of the original chosen total. -/
def finiteColumnProductTotalHomologyIso (n : ℤ) :
    H.obj (K.oppositeTotalComplex.homology n) ≅ KH.oppositeTotalComplex.homology n :=
  ((K.oppositeTotalComplex.sc n).mapHomologyIso H).symm ≪≫
    (HomologicalComplex.homologyFunctor E (.up ℤ) n).mapIso
      (finiteColumnProductTotalIso K H hz b hupper)

section HomologyNaturality

variable (L : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [L.HasTotal (.down ℤ)]
  (hzL : ∀ q r : ℤ, r < 0 → IsZero ((L.X q).X r))
  (bL : ℤ) (hupperL : ∀ q r : ℤ, bL ≤ r → IsZero ((L.X q).X r))

local instance : (H.op.mapBicomplexInt L).HasTotal (.down ℤ) :=
  hasTotal_map_of_finiteColumns L H hzL bL hupperL

/-- The exact homology comparison retains the original maps of both chosen product totals. -/
@[reassoc]
theorem finiteColumnProductTotalHomologyIso_naturality (w : K ⟶ L) (n : ℤ) :
    H.map (homologyMap (oppositeTotalMap w) n) ≫
        (finiteColumnProductTotalHomologyIso K H hz b hupper n).hom =
      (finiteColumnProductTotalHomologyIso L H hzL bL hupperL n).hom ≫
        homologyMap (oppositeTotalMap (H.op.mapBicomplexIntFunctor.map w)) n := by
  have hnat : H.map (homologyMap (oppositeTotalMap w) n) ≫
        ((K.oppositeTotalComplex.sc n).mapHomologyIso H).inv =
      ((L.oppositeTotalComplex.sc n).mapHomologyIso H).inv ≫
        homologyMap ((H.mapHomologicalComplex (.up ℤ)).map (oppositeTotalMap w)) n := by
    simpa only [HomologicalComplex.homologyMap] using
      CategoryTheory.ShortComplex.mapHomologyIso_inv_naturality
        ((HomologicalComplex.shortComplexFunctor D (.up ℤ) n).map (oppositeTotalMap w)) H
  simp only [finiteColumnProductTotalHomologyIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc]
  rw [← Category.assoc, hnat, Category.assoc, ← homologyMap_comp,
    finiteColumnProductTotalIso_naturality K H hz b hupper L hzL bL hupperL w,
    homologyMap_comp]

end HomologyNaturality

end HomologicalComplex₂
