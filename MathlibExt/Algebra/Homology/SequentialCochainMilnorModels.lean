/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SequentialCochainMilnorNaturality

/-!
# Milnor sequences on specified original limiting cones

An actual limiting cone of a degreewise split inverse cochain tower gives
the same native Roos short exact sequence on its original point. Native
uniqueness of limits supplies the comparison with the chosen limit and
retains every original leg. The corresponding Milnor maps retain the
original cone point, the native connecting map, and the original
homology projections. No homology or model isomorphism is a premise.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits Opposite

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
  (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) [HasLimit T]
  (s : ∀ (k : ℕ) (i : ℤ), (T.obj (op k)).X i ⟶ (T.obj (op (k + 1))).X i)
  (hs : ∀ (k : ℕ) (i : ℤ),
    s k i ≫ (T.map (homOfLE (Nat.le_succ k)).op).f i = 𝟙 _)
  (c : Cone T) (hc : IsLimit c)

local instance sequentialMilnorModelHomologyHasLimit (A : ℕᵒᵖ ⥤ C) : HasLimit A :=
  hasLimit_of_sequential_product_and_kernel A

/-- Native uniqueness compares an actual original limiting point with
the chosen inverse limit. -/
def sequentialCochainOriginalLimitIso : c.pt ≅ limit T :=
  hc.conePointUniqueUpToIso (limit.isLimit T)

/-- The native comparison retains every original cochain cone leg. -/
@[reassoc (attr := simp)]
theorem sequentialCochainOriginalLimitIso_hom_π (k : ℕ) :
    (sequentialCochainOriginalLimitIso T c hc).hom ≫ limit.π T (op k) =
      c.π.app (op k) :=
  IsLimit.conePointUniqueUpToIso_hom_comp hc (limit.isLimit T) (op k)

/-- The original limit point enters the original product by its actual cone legs. -/
def sequentialCochainOriginalToProduct : c.pt ⟶ sequentialProduct T :=
  Pi.lift (fun k : ℕ => c.π.app (op k))

/-- The original product inclusion retains every original cone leg. -/
@[reassoc (attr := simp)]
theorem sequentialCochainOriginalToProduct_π (k : ℕ) :
    sequentialCochainOriginalToProduct T c ≫
        Pi.π (fun k : ℕ => T.obj (op k)) k = c.π.app (op k) :=
  Pi.lift_π _ k

/-- The earned limit comparison identifies the original product inclusion. -/
@[reassoc]
theorem sequentialCochainOriginalLimitIso_hom_toProduct :
    (sequentialCochainOriginalLimitIso T c hc).hom ≫ sequentialLimitToProduct T =
      sequentialCochainOriginalToProduct T c := by
  apply Pi.hom_ext
  intro k
  simp only [Category.assoc, sequentialLimitToProduct_π,
    sequentialCochainOriginalLimitIso_hom_π, sequentialCochainOriginalToProduct_π]

/-- The original cone inclusion has zero composite with the literal Roos difference. -/
theorem sequentialCochainOriginalToProduct_difference :
    sequentialCochainOriginalToProduct T c ≫ sequentialDifference T = 0 := by
  rw [← sequentialCochainOriginalLimitIso_hom_toProduct T c hc,
    Category.assoc, sequentialLimitToProduct_comp_difference, comp_zero]

/-- The original cochain point and its original projections form the Roos short complex. -/
def sequentialCochainOriginalRoos : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (sequentialCochainOriginalToProduct T c) (sequentialDifference T)
    (sequentialCochainOriginalToProduct_difference T c hc)

/-- The native chosen-limit Roos complex compares with the original
limiting-point Roos complex, keeping both product objects and difference. -/
def sequentialCochainOriginalRoosIso :
    sequentialLimitShortComplex T ≅ sequentialCochainOriginalRoos T c hc :=
  ShortComplex.isoMk (sequentialCochainOriginalLimitIso T c hc).symm
    (Iso.refl _) (Iso.refl _)
    (by
      rw [← sequentialCochainOriginalLimitIso_hom_toProduct T c hc]
      simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
        Category.comp_id])
    (by simp [sequentialCochainOriginalRoos])

/-- The actual original limiting point has the native Roos short exact sequence. -/
theorem sequentialCochainOriginalRoos_shortExact :
    (sequentialCochainOriginalRoos T c hc).ShortExact :=
  ShortComplex.shortExact_of_iso (sequentialCochainOriginalRoosIso T c hc)
    (sequentialCochainRoos_shortExact T s hs)

/-- The native connecting map with the original limiting point as its target. -/
def sequentialCochainOriginalConnecting (n : ℤ) :
    (sequentialProduct T).homology (n - 1) ⟶ c.pt.homology n :=
  (sequentialCochainOriginalRoos_shortExact T s hs c hc).δ (n - 1) n
    (by change (n - 1) + 1 = n; omega)

/-- Native connecting-map naturality identifies the original connecting
map, with no sign or normalization premise. -/
theorem sequentialCochainOriginalConnecting_eq (n : ℤ) :
    sequentialCochainOriginalConnecting T s hs c hc n =
      sequentialCochainConnecting T s hs n ≫
        homologyMap (sequentialCochainOriginalLimitIso T c hc).inv n := by
  simpa only [sequentialCochainOriginalConnecting, sequentialCochainConnecting,
    sequentialCochainOriginalRoosIso, ShortComplex.isoMk_hom_τ₁,
    ShortComplex.isoMk_hom_τ₃, Iso.symm_hom, Iso.refl_hom,
    homologyMap_id, Category.id_comp] using
    (HomologicalComplex.HomologySequence.δ_naturality
      (sequentialCochainOriginalRoosIso T c hc).hom
      (sequentialCochainRoos_shortExact T s hs)
      (sequentialCochainOriginalRoos_shortExact T s hs c hc)
      (n - 1) n (by change (n - 1) + 1 = n; omega)).symm

/-- The canonical Milnor maps on the original specified limiting point. -/
def sequentialCochainMilnorOriginal (n : ℤ) : ShortComplex C :=
  ShortComplex.mk
    ((sequentialCochainMilnor T s hs n).f ≫
      homologyMap (sequentialCochainOriginalLimitIso T c hc).inv n)
    (homologyMap (sequentialCochainOriginalLimitIso T c hc).hom n ≫
      (sequentialCochainMilnor T s hs n).g)
    (by
      have hInv : homologyMap (sequentialCochainOriginalLimitIso T c hc).inv n ≫
          homologyMap (sequentialCochainOriginalLimitIso T c hc).hom n = 𝟙 _ := by
        rw [← homologyMap_comp, Iso.inv_hom_id, homologyMap_id]
      calc
        _ = (sequentialCochainMilnor T s hs n).f ≫
            ((homologyMap (sequentialCochainOriginalLimitIso T c hc).inv n ≫
              homologyMap (sequentialCochainOriginalLimitIso T c hc).hom n) ≫
                (sequentialCochainMilnor T s hs n).g) := by simp only [Category.assoc]
        _ = (sequentialCochainMilnor T s hs n).f ≫
            (sequentialCochainMilnor T s hs n).g := by rw [hInv, Category.id_comp]
        _ = 0 := (sequentialCochainMilnor T s hs n).zero)

/-- The original-point Milnor sequence is compared by the earned
native homology map of the limiting-point isomorphism. -/
def sequentialCochainMilnorOriginalIso (n : ℤ) :
    sequentialCochainMilnor T s hs n ≅ sequentialCochainMilnorOriginal T s hs c hc n :=
  ShortComplex.isoMk (Iso.refl _)
    ((homologyFunctor C (ComplexShape.up ℤ) n).mapIso
      (sequentialCochainOriginalLimitIso T c hc)).symm
    (Iso.refl _)
    (by simp [sequentialCochainMilnorOriginal])
    (by
      change homologyMap (sequentialCochainOriginalLimitIso T c hc).inv n ≫
          (homologyMap (sequentialCochainOriginalLimitIso T c hc).hom n ≫
            (sequentialCochainMilnor T s hs n).g) =
        (sequentialCochainMilnor T s hs n).g ≫ 𝟙 _
      rw [← Category.assoc, ← homologyMap_comp, Iso.inv_hom_id,
        homologyMap_id, Category.id_comp, Category.comp_id])

/-- The original limiting point has the canonical Milnor short exact sequence. -/
theorem sequentialCochainMilnorOriginal_shortExact (n : ℤ) :
    (sequentialCochainMilnorOriginal T s hs c hc n).ShortExact :=
  ShortComplex.shortExact_of_iso (sequentialCochainMilnorOriginalIso T s hs c hc n)
    (sequentialCochainMilnor_shortExact T s hs n)

/-- The first Milnor map on the original point reads the native
original-point connecting map of the original Roos short exact sequence. -/
@[reassoc (attr := simp)]
theorem sequentialCochainMilnorOriginal_π_f (n : ℤ) :
    sequentialLimOneπ (sequentialCochainHomologyTower T (n - 1)) ≫
        (sequentialCochainMilnorOriginal T s hs c hc n).f =
      (sequentialCochainProductHomologyIso T (n - 1)).inv ≫
        sequentialCochainOriginalConnecting T s hs c hc n := by
  change sequentialLimOneπ (sequentialCochainHomologyTower T (n - 1)) ≫
      ((sequentialCochainMilnor T s hs n).f ≫
        homologyMap (sequentialCochainOriginalLimitIso T c hc).inv n) = _
  rw [← Category.assoc, sequentialCochainMilnor_π_f,
    Category.assoc, sequentialCochainOriginalConnecting_eq]

/-- The last Milnor map on the original point retains every original
homology projection of its actual limiting cone. -/
@[reassoc (attr := simp)]
theorem sequentialCochainMilnorOriginal_g_π (n : ℤ) (k : ℕ) :
    (sequentialCochainMilnorOriginal T s hs c hc n).g ≫
        limit.π (sequentialCochainHomologyTower T n) (op k) =
      homologyMap (c.π.app (op k)) n := by
  simp only [sequentialCochainMilnorOriginal, ShortComplex.mk_g,
    Category.assoc, sequentialCochainMilnor_g_π,
    ← homologyMap_comp, sequentialCochainOriginalLimitIso_hom_π]

end HomologicalComplex
