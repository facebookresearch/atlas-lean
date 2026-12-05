/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHNativeCoendComparison
public import MathlibExt.AlgebraicTopology.SimplicialSet.DerivedNativeRealizationAssociativity
public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.CGWHModelClasses
public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.HornRLPSingularRLP
public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.LegacyTopCat.TopCatHornCellWeakHomotopy
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma

/-!
# The chosen native realization comparison in the CGWH weak localization

For the coefficient model with the original Kan fibration class, realization preserves
weak equivalences between cofibrant simplicial sets. The proof uses the actual realized
horns and Brown factorization, with target the original CGWH weak-homotopy class.
This inverts the actual generated Reedy counit on the tensor of the chosen replacements.
The comparison then uses the original CGWH tensorator and its two weighted generator formulas.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v wκ uH vH

open CategoryTheory Limits MorphismProperty Opposite MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators
  (realization scalar geometricComparison geometricGenerator
    geometricComparison_generator_fst geometricComparison_generator_snd)

namespace SSet.DerivedNativeRealizationTensor

/-- The selected native CGWH weak class is tested by its original underlying topological map. -/
theorem cgwhWeak_iff_underlying {X Y : CGWH.{u, v}} (f : X ⟶ Y) :
    CGWH.weakHomotopyEquivalences.{u, v} f ↔
      TopCat.weakHomotopyEquivalences (CGWH.cgwhToTop.{u, v}.map f) := Iff.rfl

/-- The actual geometric realization of a simplicial anodyne extension is a native CGWH weak
homotopy equivalence, by lifting against the original realized horns. -/
theorem toCGWH_map_anodyne_weak {X Y : SSet.{v}} (f : X ⟶ Y) (hf : SSet.anodyneExtensions f) :
    CGWH.weakHomotopyEquivalences.{u, v} (SSet.toCGWH.{u, v}.map f) := by
  change TopCat.weakHomotopyEquivalences (SSet.toTop.map f)
  apply TopCat.horn_llp_le_weakHomotopyEquivalences
  rw [SSet.anodyneExtensions_eq_llp_rlp] at hf
  intro A B p hp
  exact (sSetTopAdj.hasLiftingProperty_iff f p).mpr
    (hf _ (TopCat.hornRLP_iff_toSSet_mem_J_rlp.mp hp))

variable [ModelCategory SSet.{v}]
  (hfib : fibrations SSet.{v} = SSet.modelCategoryQuillen.J.{v}.rlp)

include hfib in
/-- The specified coefficient model has the original trivial cofibrations as soon as its
fibrations are the literal Kan horn-right class. -/
theorem coefficient_trivialCofibrations_eq_anodyne :
    trivialCofibrations SSet.{v} = SSet.anodyneExtensions.{v} := by
  rw [SSet.anodyneExtensions_eq_llp_rlp, ← hfib]
  exact (llp_eq_of_wfs (trivialCofibrations SSet.{v}) (fibrations SSet.{v})).symm

include hfib in
/-- Actual geometric realization sends a weak map between cofibrant coefficients to the
specified native CGWH class. No target model or preservation premise is needed. -/
theorem toCGWH_map_weak_of_cofibrant {X Y : SSet.{v}} (f : X ⟶ Y)
    (hf : weakEquivalences SSet.{v} f) (hX : IsCofibrant X) (hY : IsCofibrant Y) :
    CGWH.weakHomotopyEquivalences.{u, v} (SSet.toCGWH.{u, v}.map f) := by
  let F := SSet.toCGWH.{u, v}
  let W := CGWH.weakHomotopyEquivalences.{u, v}
  let _ : W.HasTwoOutOfThreeProperty := inferInstanceAs
    ((TopCat.weakHomotopyEquivalences.inverseImage
      CGWH.cgwhToTop.{u, v}).HasTwoOutOfThreeProperty)
  let _ : WeakEquivalence f := (weakEquivalence_iff f).mpr hf
  let _ : IsCofibrant X := hX
  let _ : IsCofibrant Y := hY
  let h : CofibrantBrownFactorization f := Classical.choice inferInstance
  have weakTriv {A B : SSet.{v}} (i : A ⟶ B) (hi : trivialCofibrations SSet.{v} i) :
      W (F.map i) :=
    toCGWH_map_anodyne_weak i ((coefficient_trivialCofibrations_eq_anodyne hfib) ▸ hi)
  have hi := weakTriv h.i (mem_trivialCofibrations h.i)
  have hs := weakTriv h.s (mem_trivialCofibrations h.s)
  have hsp : W (F.map h.s ≫ F.map h.p) := by
    rw [← F.map_comp, h.s_p, F.map_id]
    apply (cgwhWeak_iff_underlying _).2
    rw [CGWH.cgwhToTop.{u, v}.map_id (F.obj Y)]
    exact TopCat.horn_llp_le_weakHomotopyEquivalences _
      (TopCat.realizedHornInclusions.rlp.llp.id_mem _)
  have hp := W.of_precomp _ _ hs hsp
  rw [← h.fac, F.map_comp]
  exact W.comp_mem _ _ hi hp

variable {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData SSet.{v} κ)
  {U : SSet.{v}ᵒᵖ ⥤ SSet.{v} ⥤ SSet.{v}} (tc : scalar.{v} ⊣₂ U)
  {V : SSet.{v} → SSet.{v} ⥤ SSet.{v}ᵒᵖ} (sk : ∀ X, V X ⊣ U.flip.obj X)
  (cof_cof : ∀ ⦃K K' : SSet.{v}⦄ (k : K ⟶ K') ⦃A B : SSet.{v}⦄ (i : A ⟶ B),
    Mono k → cofibrations SSet.{v} i →
      cofibrations SSet.{v} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{v}⦄ (k : K ⟶ K') ⦃A B : SSet.{v}⦄ (i : A ⟶ B),
    Mono k → trivialCofibrations SSet.{v} i →
      trivialCofibrations SSet.{v} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (hcof : cofibrations SSet.{v} = monomorphisms SSet.{v})

local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "F" => SSet.toCGWH

include hfib tc sk cof_cof cof_triv hcof in
/-- The actual generated Reedy counit is sent to the original CGWH weak class. -/
theorem geometricCounit_weak (T : SimplicialObject SSet.{v}) :
    CGWH.weakHomotopyEquivalences.{u, v}
      (SSet.toCGWH.{u, v}.map (realization.map ((q).app T))) :=
  toCGWH_map_weak_of_cofibrant hfib _
    ((weakEquivalence_iff _).mp (realization_counit_weak d tc sk cof_cof cof_triv hcof T))
    (coefficient_cofibrant hcof _) (coefficient_cofibrant hcof _)

variable {H : Type uH} [Category.{vH} H] (loc : CGWH.{u, v} ⥤ H)
  [loc.IsLocalization (CGWH.weakHomotopyEquivalences.{u, v})]

/-- Invert exactly the geometric realization of the original chosen counit. -/
def localizedGeometricCounit (T : SimplicialObject SSet.{v}) :
    loc.obj ((F).obj (realization.obj ((Q).obj T))) ≅ loc.obj ((F).obj (realization.obj T)) :=
  Localization.isoOfHom loc (CGWH.weakHomotopyEquivalences.{u, v})
    ((F).map (realization.map ((q).app T)))
    (geometricCounit_weak hfib d tc sk cof_cof cof_triv hcof T)

/-- The actual binary comparison in the native CGWH weak localization. The source replaces
the tensor of the two chosen replacements again, and the target is the original CGWH product. -/
def localizedGeometricComparison (X Y : SimplicialObject SSet.{v}) :
    loc.obj ((F).obj (realization.obj ((Q).obj ((Q).obj X ⊗ (Q).obj Y)))) ≅
      loc.obj ((F).obj (realization.obj ((Q).obj X)) ⨯ (F).obj (realization.obj ((Q).obj Y))) :=
  localizedGeometricCounit hfib d tc sk cof_cof cof_triv hcof loc ((Q).obj X ⊗ (Q).obj Y) ≪≫
    loc.mapIso (geometricComparison ((Q).obj X) ((Q).obj Y))

/-- The forward map is the actual generated counit followed by the geometric comparison. -/
theorem localizedGeometricComparison_hom (X Y : SimplicialObject SSet.{v}) :
    (localizedGeometricComparison hfib d tc sk cof_cof cof_triv hcof loc X Y).hom =
      loc.map ((F).map (realization.map ((q).app ((Q).obj X ⊗ (Q).obj Y)))) ≫
        loc.map (geometricComparison ((Q).obj X) ((Q).obj Y)).hom := rfl

/-- On a generator of the tensor of the chosen replacements, the first projection is the
original geometric generator map with the original first coefficient projection. -/
theorem localizedGeometricComparison_generator_fst (X Y : SimplicialObject SSet.{v})
    (i : SimplexCategory) :
    loc.map (geometricGenerator ((Q).obj X ⊗ (Q).obj Y) i) ≫
      (localizedGeometricCounit hfib d tc sk cof_cof cof_triv hcof loc
        ((Q).obj X ⊗ (Q).obj Y)).inv ≫
      (localizedGeometricComparison hfib d tc sk cof_cof cof_triv hcof loc X Y).hom ≫
      loc.map Limits.prod.fst =
    loc.map (Limits.prod.map (𝟙 ((F).obj (SSet.stdSimplex.obj i)))
      ((F).map (CartesianMonoidalCategory.fst (((Q).obj X).obj (op i)) (((Q).obj Y).obj (op i)))) ≫
        geometricGenerator ((Q).obj X) i) := by
  rw [localizedGeometricComparison, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Functor.mapIso_hom, ← loc.map_comp, ← loc.map_comp, geometricComparison_generator_fst]

/-- The literal second projection, using the same original weight and counit. -/
theorem localizedGeometricComparison_generator_snd (X Y : SimplicialObject SSet.{v})
    (i : SimplexCategory) :
    loc.map (geometricGenerator ((Q).obj X ⊗ (Q).obj Y) i) ≫
      (localizedGeometricCounit hfib d tc sk cof_cof cof_triv hcof loc
        ((Q).obj X ⊗ (Q).obj Y)).inv ≫
      (localizedGeometricComparison hfib d tc sk cof_cof cof_triv hcof loc X Y).hom ≫
      loc.map Limits.prod.snd =
    loc.map (Limits.prod.map (𝟙 ((F).obj (SSet.stdSimplex.obj i)))
      ((F).map (CartesianMonoidalCategory.snd (((Q).obj X).obj (op i)) (((Q).obj Y).obj (op i)))) ≫
        geometricGenerator ((Q).obj Y) i) := by
  rw [localizedGeometricComparison, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Functor.mapIso_hom, ← loc.map_comp, ← loc.map_comp, geometricComparison_generator_snd]

end SSet.DerivedNativeRealizationTensor
