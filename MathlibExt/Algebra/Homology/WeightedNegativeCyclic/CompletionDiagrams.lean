/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnDiagrams
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CompletionMilnor

/-!
# Functorial negative-cyclic homotopy completion

A normalized diagram of actual negative products has its canonical map to
the native holim diagram of finite columns. Every component is the earned
completion map. The homology comparison is a natural isomorphism of the
actual homology functors. The native Milnor sequences form a diagram
without requiring coherence of the degreewise section choices.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams

universe u v w

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CompletionDiagrams

variable {R : Type u} [CommRing R] {J : Type v} [Category.{w} J]
  (F : J ⥤ GradedMixed R) (p : ℤ) (D : NegativeCyclicDiagram F p)

/-- The native holim functor of the actual finite-column diagram. -/
def holimFunctor : J ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  ColumnDiagrams.towerFunctor F p D ⋙ CochainComplex.sequentialHomotopyLimitFunctor

/-- The canonical transformation from full negative products to truncation holims. -/
def comparison : D.complex ⟶ holimFunctor F p D :=
  (ColumnDiagrams.productLimitNatIso F p D).hom ≫
    whiskerLeft (ColumnDiagrams.towerFunctor F p D)
      CochainComplex.sequentialLimitToHomotopyLimitNatTrans

/-- The actual diagram component is the original completion map of its normalized model. -/
theorem comparison_app (j : J) :
    (comparison F p D).app j = HomotopyCompletion.comparison (D.toModel j) := rfl

/-- Every diagram component is a quasi-isomorphism earned from its own finite-column sections. -/
instance comparison_app_quasiIso (j : J) : QuasiIso ((comparison F p D).app j) := by
  rw [comparison_app]
  infer_instance

/-- Taking the actual cochain homology gives a natural comparison isomorphism. -/
def homologyComparison (n : ℤ) :
    D.complex ⋙ homologyFunctor (ModuleCat.{u} R) (.up ℤ) n ≅
      holimFunctor F p D ⋙ homologyFunctor (ModuleCat.{u} R) (.up ℤ) n :=
  NatIso.ofComponents (fun j => asIso (homologyMap ((comparison F p D).app j) n))
    (fun f => by
      simpa only [← homologyMap_comp] using
        congrArg (fun φ => homologyMap φ n) ((comparison F p D).naturality f))

/-- The forward component is homology of the literal completion chain map. -/
theorem homologyComparison_hom_app (n : ℤ) (j : J) :
    (homologyComparison F p D n).hom.app j =
      homologyMap (HomotopyCompletion.comparison (D.toModel j)) n := rfl

/-- The inverse is the inverse of the same earned component comparison. -/
theorem homologyComparison_inv_app (n : ℤ) (j : J) :
    (homologyComparison F p D n).inv.app j =
      (HomotopyCompletion.homologyIso (D.toModel j) n).inv := rfl

/-- The actual diagram's Milnor sequence, including its concrete lim¹ term. -/
def milnorFunctor (n : ℤ) : J ⥤ ShortComplex (ModuleCat.{u} R) where
  obj j := CompletionMilnor.sequence (D.toModel j) n
  map {i j} f := CompletionMilnor.sequenceMap (D.toModel i) (D.toModel j)
    (F.map f) (D.complex.map f) (D.map_eq i j f) n
  map_id i := by
    apply ShortComplex.hom_ext
    · simp [CompletionMilnor.sequenceMap_first, F.map_id, D.complex.map_id,
        ColumnTower.map, ColumnMaps.map_id, sequentialHomologyTowerMap_id,
        sequentialLimOneMap_id]
    · simp [CompletionMilnor.sequenceMap_middle, D.complex.map_id]
    · simp [CompletionMilnor.sequenceMap_last, F.map_id, D.complex.map_id,
        ColumnTower.map, ColumnMaps.map_id, sequentialHomologyTowerMap_id]
  map_comp {i j k} f g := by
    apply ShortComplex.hom_ext
    · simp [CompletionMilnor.sequenceMap_first, F.map_comp, D.complex.map_comp,
        ColumnTower.map, ColumnMaps.map_comp, sequentialHomologyTowerMap_comp,
        sequentialLimOneMap_comp]
    · simp [CompletionMilnor.sequenceMap_middle, D.complex.map_comp, homologyMap_comp]
    · simp [CompletionMilnor.sequenceMap_last, F.map_comp, D.complex.map_comp,
        ColumnTower.map, ColumnMaps.map_comp, sequentialHomologyTowerMap_comp, Functor.map_comp]

/-- Every Milnor diagram component is the actual short exact sequence. -/
theorem milnorFunctor_shortExact (n : ℤ) (j : J) :
    ((milnorFunctor F p D n).obj j).ShortExact :=
  CompletionMilnor.sequence_shortExact (D.toModel j) n

/-- The middle-component coefficient map is the original full-product homology map. -/
theorem milnorFunctor_map_middle (n : ℤ) {i j : J} (f : i ⟶ j) :
    ((milnorFunctor F p D n).map f).τ₂ = homologyMap (D.complex.map f) n :=
  CompletionMilnor.sequenceMap_middle (D.toModel i) (D.toModel j)
    (F.map f) (D.complex.map f) (D.map_eq i j f) n

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CompletionDiagrams
