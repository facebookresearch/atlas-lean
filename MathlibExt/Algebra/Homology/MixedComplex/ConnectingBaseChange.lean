/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Connecting

/-!
# Exact base change of nonsplit mixed connecting morphisms

An additive functor acts on the actual differential and mixed operator. If it
preserves finite limits and finite colimits, its canonical homology comparisons
intertwine both the connecting map and the degree-one operator. In particular,
the signed connecting square is transported without a splitting or a presumed
homology isomorphism.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC uD vC vD

namespace MixedComplex.NonsplitConnecting

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- Apply the functor to the actual underlying complex and every B component. -/
def imageObj (M : MixedComplex C) : MixedComplex D where
  underlying := (F.mapHomologicalComplex (.down ℕ)).obj M.underlying
  B n := F.map (M.B n)
  B_sq n := by rw [← F.map_comp, M.B_comp_B, F.map_zero]
  B_b_zero := by
    change F.map (M.B 0) ≫ F.map (M.underlying.d 1 0) = 0
    rw [← F.map_comp, M.B_zero_comp_d, F.map_zero]
  anticomm n := by
    change F.map (M.B (n + 1)) ≫ F.map (M.underlying.d (n + 2) (n + 1)) +
      F.map (M.underlying.d (n + 1) n) ≫ F.map (M.B n) = 0
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, M.anticomm, F.map_zero]

/-- The mixed object comparison keeps the actual F-image of B. -/
@[simp]
theorem imageObj_B (M : MixedComplex C) (n : ℕ) : (imageObj F M).B n = F.map (M.B n) := rfl

/-- The underlying complex is the native degreewise functor image. -/
@[simp]
theorem imageObj_underlying (M : MixedComplex C) :
    (imageObj F M).underlying = (F.mapHomologicalComplex (.down ℕ)).obj M.underlying := rfl

/-- Apply the same functor to a mixed map, preserving its B equation. -/
def imageHom {M N : MixedComplex C} (f : M ⟶ N) : imageObj F M ⟶ imageObj F N where
  underlying := (F.mapHomologicalComplex (.down ℕ)).map f.underlying
  comm_B' n := by
    change F.map (f.underlying.f n) ≫ F.map (N.B n) =
      F.map (M.B n) ≫ F.map (f.underlying.f (n + 1))
    rw [← F.map_comp, ← F.map_comp, f.comm_B]

/-- Mixed base change is functorial on the actual chain maps. -/
def imageFunctor : MixedComplex C ⥤ MixedComplex D where
  obj M := imageObj F M
  map f := imageHom F f
  map_id M := by
    apply MixedComplex.hom_ext
    exact (F.mapHomologicalComplex (.down ℕ)).map_id M.underlying
  map_comp f g := by
    apply MixedComplex.hom_ext
    exact (F.mapHomologicalComplex (.down ℕ)).map_comp f.underlying g.underlying

instance imageFunctor_additive : (imageFunctor F).Additive where
  map_add f g := by
    apply MixedComplex.hom_ext
    exact (F.mapHomologicalComplex (.down ℕ)).map_add f.underlying g.underlying

/-- The functor image retains the original mapped component in every degree. -/
@[simp]
theorem imageHom_f {M N : MixedComplex C} (f : M ⟶ N) (n : ℕ) :
    (imageHom F f).underlying.f n = F.map (f.underlying.f n) := rfl

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Exactness of the image is obtained from exactness of F, without input splittings. -/
theorem imageShortExact (S : ShortComplex (MixedComplex C))
    (hS : (S.map (MixedComplex.underlyingFunctor C)).ShortExact) :
    ((S.map (imageFunctor F)).map (MixedComplex.underlyingFunctor D)).ShortExact := by
  change ((S.map (MixedComplex.underlyingFunctor C)).map
    (F.mapHomologicalComplex (.down ℕ))).ShortExact
  exact hS.map_of_exact (F.mapHomologicalComplex (.down ℕ))

/-- The canonical homology comparison is a conclusion of exactness of F. -/
def homologyComparison (M : MixedComplex C) (n : ℕ) :
    (imageObj F M).underlying.homology n ≅ F.obj (M.underlying.homology n) :=
  (HomologicalComplex.mapHomologyFunctorIso n F).app M.underlying

/-- Forward comparison on the original cycle quotient. -/
@[reassoc]
theorem homologyπ_comparison (M : MixedComplex C) (n : ℕ) :
    (imageObj F M).underlying.homologyπ n ≫ (homologyComparison F M n).hom =
      ((M.underlying.sc n).mapCyclesIso F).hom ≫ F.map (M.underlying.homologyπ n) :=
  ShortComplex.homologyπ_comp_mapHomologyIso_hom (M.underlying.sc n) F

/-- The canonical cycle comparison retains the original cycle inclusion. -/
@[reassoc]
theorem cycles_comparison_i (M : MixedComplex C) (n : ℕ) :
    ((M.underlying.sc n).mapCyclesIso F).hom ≫ F.map (M.underlying.iCycles n) =
      (imageObj F M).underlying.iCycles n :=
  (M.underlying.sc n).mapCyclesIso_hom_iCycles F

/-- Exact base change carries the actual B-cycle map to its F-image. -/
@[reassoc]
theorem cyclesB_image (M : MixedComplex C) (n : ℕ) :
    (imageObj F M).cyclesB n ≫ ((M.underlying.sc (n + 1)).mapCyclesIso F).hom =
      ((M.underlying.sc n).mapCyclesIso F).hom ≫ F.map (M.cyclesB n) := by
  let K := imageObj F M
  let e₀ := (M.underlying.sc n).mapCyclesIso F
  let e₁ := (M.underlying.sc (n + 1)).mapCyclesIso F
  apply (cancel_mono (F.map (M.underlying.iCycles (n + 1)))).1
  calc
    _ = K.cyclesB n ≫ K.underlying.iCycles (n + 1) := by
      rw [Category.assoc, cycles_comparison_i F M (n + 1)]
    _ = K.underlying.iCycles n ≫ K.B n := K.cyclesB_iCycles n
    _ = (e₀.hom ≫ F.map (M.underlying.iCycles n)) ≫ F.map (M.B n) := by
      rw [cycles_comparison_i F M n]
      rfl
    _ = e₀.hom ≫ F.map (M.underlying.iCycles n ≫ M.B n) := by
      rw [Category.assoc, F.map_comp]
    _ = e₀.hom ≫ F.map (M.cyclesB n ≫ M.underlying.iCycles (n + 1)) := by
      rw [M.cyclesB_iCycles]
    _ = _ := by rw [F.map_comp, Category.assoc]

/-- The canonical exact-functor homology comparison commutes with B. -/
@[reassoc]
theorem homologyB_image (M : MixedComplex C) (n : ℕ) :
    (imageObj F M).homologyB n ≫ (homologyComparison F M (n + 1)).hom =
      (homologyComparison F M n).hom ≫ F.map (M.homologyB n) := by
  let K := imageObj F M
  apply (cancel_epi (K.underlying.homologyπ n)).1
  calc
    _ = (K.cyclesB n ≫ K.underlying.homologyπ (n + 1)) ≫
        (homologyComparison F M (n + 1)).hom := by
      rw [← Category.assoc, K.homologyπ_homologyB]
    _ = (K.cyclesB n ≫ ((M.underlying.sc (n + 1)).mapCyclesIso F).hom) ≫
        F.map (M.underlying.homologyπ (n + 1)) := by
      rw [Category.assoc, homologyπ_comparison, ← Category.assoc]
    _ = (((M.underlying.sc n).mapCyclesIso F).hom ≫ F.map (M.cyclesB n)) ≫
        F.map (M.underlying.homologyπ (n + 1)) := by rw [cyclesB_image]
    _ = ((M.underlying.sc n).mapCyclesIso F).hom ≫
        F.map (M.cyclesB n ≫ M.underlying.homologyπ (n + 1)) := by
      rw [Category.assoc, F.map_comp]
    _ = ((M.underlying.sc n).mapCyclesIso F).hom ≫
        F.map (M.underlying.homologyπ n ≫ M.homologyB n) := by rw [M.homologyπ_homologyB]
    _ = (K.underlying.homologyπ n ≫ (homologyComparison F M n).hom) ≫
        F.map (M.homologyB n) := by
      rw [F.map_comp, ← Category.assoc, ← homologyπ_comparison]
    _ = _ := Category.assoc _ _ _

/-- Conjugating the image B map recovers the actual F-image of the source B map. -/
theorem homologyB_image_conjugate (M : MixedComplex C) (n : ℕ) :
    (homologyComparison F M n).inv ≫ (imageObj F M).homologyB n ≫
        (homologyComparison F M (n + 1)).hom = F.map (M.homologyB n) := by
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
    congrArg (fun g => (homologyComparison F M n).inv ≫ g) (homologyB_image F M n)

/-- Exact base change commutes with the native nonsplit connecting morphism. -/
theorem connecting_image_conjugate (S : ShortComplex (MixedComplex C))
    (hS : (S.map (MixedComplex.underlyingFunctor C)).ShortExact) (n : ℕ) :
    (homologyComparison F S.X₃ (n + 1)).inv ≫
        connecting (S.map (imageFunctor F)) (imageShortExact F S hS) n ≫
        (homologyComparison F S.X₁ n).hom = F.map (connecting S hS n) := by
  exact hS.delta_mapFunctor F (n + 1) n (by rfl)

/-- The connecting square in forward comparison coordinates. -/
@[reassoc]
theorem connecting_image (S : ShortComplex (MixedComplex C))
    (hS : (S.map (MixedComplex.underlyingFunctor C)).ShortExact) (n : ℕ) :
    connecting (S.map (imageFunctor F)) (imageShortExact F S hS) n ≫
        (homologyComparison F S.X₁ n).hom =
      (homologyComparison F S.X₃ (n + 1)).hom ≫ F.map (connecting S hS n) := by
  apply (cancel_epi (homologyComparison F S.X₃ (n + 1)).inv).1
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using connecting_image_conjugate F S hS n

/-- The composed Bδ edge transports with its exact order and explicit sign. -/
theorem connecting_B_image (S : ShortComplex (MixedComplex C))
    (hS : (S.map (MixedComplex.underlyingFunctor C)).ShortExact) (n : ℕ) :
    (homologyComparison F S.X₃ (n + 1)).inv ≫
        connecting (S.map (imageFunctor F)) (imageShortExact F S hS) n ≫
        (imageObj F S.X₁).homologyB n ≫
        (homologyComparison F S.X₁ (n + 1)).hom =
      -(F.map (S.X₃.homologyB (n + 1) ≫ connecting S hS (n + 1))) := by
  rw [homologyB_image]
  rw [reassoc_of% (connecting_image_conjugate F S hS n)]
  rw [← F.map_comp, connecting_homologyB_eq_neg, F.map_neg]

/-- The opposite composed edge is the actual functor image of B followed by δ. -/
theorem B_connecting_image (S : ShortComplex (MixedComplex C))
    (hS : (S.map (MixedComplex.underlyingFunctor C)).ShortExact) (n : ℕ) :
    (homologyComparison F S.X₃ (n + 1)).inv ≫ (imageObj F S.X₃).homologyB (n + 1) ≫
        connecting (S.map (imageFunctor F)) (imageShortExact F S hS) (n + 1) ≫
        (homologyComparison F S.X₁ (n + 1)).hom =
      F.map (S.X₃.homologyB (n + 1) ≫ connecting S hS (n + 1)) := by
  rw [connecting_image]
  rw [reassoc_of% (homologyB_image_conjugate F S.X₃ (n + 1)), ← F.map_comp]

end MixedComplex.NonsplitConnecting
