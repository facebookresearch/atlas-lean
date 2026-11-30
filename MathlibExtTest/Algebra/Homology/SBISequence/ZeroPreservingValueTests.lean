/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.SBISequence.Colimits
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.Algebra.Group.TypeTags.Basic
public meta import Lean.Elab.Tactic.Omega
public meta import Mathlib.Tactic.FinCases

/-!
# Zero-preserving SBI transport outside preadditive categories

The ambient category is the native category of groups. No preadditive or abelian
structure is supplied. Three coordinate projections have distinct nonzero I, S
and B values2,3,5, while their adjacent composites are the zero group homomorphism.

The coefficient functor is X↦X×X. A nonconstant Fin2 diagram pads three integer
coordinates into four. Native terminal-index cocones provide its colimits and
their preservation. The actual stage, product and final-index legs retain all
three projection values.
-/

noncomputable section

open CategoryTheory Limits

namespace ZeroPreservingSBIValueTests

private abbrev C := GrpCat.{0}
private abbrev trivial : C := GrpCat.of PUnit
private abbrev htrivial := GrpCat.isZero_of_subsingleton trivial
private instance : HasZeroMorphisms C := htrivial.hasZeroMorphisms

private theorem group_zero_apply (X Y : C) (x : X) : (0 : X ⟶ Y) x = 1 := by
  change (htrivial.to_ Y).hom ((htrivial.from_ X).hom x) = 1
  have hx : (htrivial.from_ X).hom x = 1 := Subsingleton.elim _ _
  rw [hx, map_one]

private def doubling : C ⥤ C where
  obj X := GrpCat.of (X × X)
  map f := GrpCat.ofHom (f.hom.prodMap f.hom)
  map_id X := by apply GrpCat.ext; intro x; rfl
  map_comp f g := by apply GrpCat.ext; intro x; rfl

private instance : doubling.PreservesZeroMorphisms where
  map_zero X Y := by
    apply GrpCat.ext
    intro x
    change ((0 : X ⟶ Y) x.1, (0 : X ⟶ Y) x.2) =
      (0 : GrpCat.of (X × X) ⟶ GrpCat.of (Y × Y)) x
    rw [group_zero_apply, group_zero_apply, group_zero_apply]
    rfl

private abbrev A (n : ℕ) : C := GrpCat.of (Multiplicative (Fin (n + 3) → ℤ))

private def axis (n : ℕ) (i : Fin 3) : A n ⟶ A n :=
  GrpCat.ofHom
    { toFun x := Multiplicative.ofAdd
        (fun j => if j.val = i.val then Multiplicative.toAdd x j else 0)
      map_one' := by
        change (fun j : Fin (n + 3) => if j.val = i.val then (0 : ℤ) else 0) = 0
        funext j
        simp
      map_mul' := by
        intro x y
        change (fun j : Fin (n + 3) =>
          if j.val = i.val then Multiplicative.toAdd x j + Multiplicative.toAdd y j else 0) =
          fun j => (if j.val = i.val then Multiplicative.toAdd x j else 0) +
            (if j.val = i.val then Multiplicative.toAdd y j else 0)
        funext j
        split_ifs <;> rfl }

private theorem axis_comp_zero (n : ℕ) (i j : Fin 3) (hij : i ≠ j) :
    axis n i ≫ axis n j = 0 := by
  apply GrpCat.ext
  intro x
  rw [group_zero_apply]
  change (fun q : Fin (n + 3) => if q.val = j.val then
    (if q.val = i.val then Multiplicative.toAdd x q else 0) else 0) = 0
  funext q
  by_cases hq : q.val = j.val
  · have hi : q.val ≠ i.val := by
      intro h
      exact hij (Fin.ext (h.symm.trans hq))
    simp [hq, hi]
  · simp [hq]

private def raw (n : ℕ) : NatSBIDiagram (A := C) where
  H _ := A n
  HC _ := A n
  I _ := axis n 0
  S _ := axis n 1
  B _ := axis n 2
  S_comp_B _ := axis_comp_zero n 1 2 (by decide)
  B_comp_I _ := axis_comp_zero n 2 0 (by decide)
  I_comp_S _ := axis_comp_zero n 0 1 (by decide)

private def pad : A 0 ⟶ A 1 :=
  GrpCat.ofHom
    { toFun x := Multiplicative.ofAdd
        (fun j => if h : j.val < 3 then Multiplicative.toAdd x ⟨j.val, h⟩ else 0)
      map_one' := by
        change (fun j : Fin 4 => if _ : j.val < 3 then (0 : ℤ) else 0) = 0
        funext j
        split_ifs <;> rfl
      map_mul' := by
        intro x y
        funext j
        by_cases h : j.val < 3 <;> simp [h] }

private theorem axis_pad (i : Fin 3) : axis 0 i ≫ pad = pad ≫ axis 1 i := by
  apply GrpCat.ext
  intro x
  funext j
  by_cases h : j.val < 3 <;> by_cases hi : j.val = i.val <;>
    simp [axis, pad, GrpCat.comp_apply, h, hi]

private def padSBI : raw 0 ⟶ raw 1 where
  hMap _ := pad
  hcMap _ := pad
  I_naturality _ := axis_pad 0
  S_naturality _ := axis_pad 1
  B_naturality _ := axis_pad 2

private abbrev J := Fin 2
private abbrev last : J := 1
private abbrev hlast : IsTerminal last := isTerminalTop
private instance : IsConnected J := isConnected_of_isTerminal J hlast

private instance : HasColimitsOfShape J C where
  has_colimit K := HasColimit.mk
    ⟨coconeOfDiagramTerminal hlast K, colimitOfDiagramTerminal hlast K⟩

private instance : PreservesColimitsOfShape J doubling where
  preservesColimit {K} :=
    preservesColimit_of_preserves_colimit_cocone (colimitOfDiagramTerminal hlast K)
      (IsColimit.ofIsoColimit (colimitOfDiagramTerminal hlast (K ⋙ doubling))
        (Cocone.ext (Iso.refl _) (by intro j; simp [coconeOfDiagramTerminal])))

private abbrev family : J ⥤ NatSBIDiagram (A := C) := ComposableArrows.mk₁ padSBI
private abbrev mappedFamily := family ⋙ NatSBIDiagram.mapFunctor doubling
private abbrev sourceColimit := NatSBIDiagram.colimitDiagram family
private abbrev mappedColimit := NatSBIDiagram.colimitDiagram mappedFamily

private def sourceCocone : Cocone family := coconeOfDiagramTerminal hlast family
private def mappedCocone : Cocone mappedFamily := coconeOfDiagramTerminal hlast mappedFamily

private def sourceLift : sourceColimit ⟶ raw 1 :=
  NatSBIDiagram.colimitFunctor.map sourceCocone.ι ≫
    (NatSBIDiagram.constantColimitIso (J := J) (raw 1)).hom

private def mappedLift : mappedColimit ⟶ (NatSBIDiagram.mapFunctor doubling).obj (raw 1) :=
  NatSBIDiagram.colimitFunctor.map mappedCocone.ι ≫
    (NatSBIDiagram.constantColimitIso (J := J)
      ((NatSBIDiagram.mapFunctor doubling).obj (raw 1))).hom

private theorem source_leg (j : J) : NatSBIDiagram.ιColimit family j ≫ sourceLift =
    sourceCocone.ι.app j := by
  rw [sourceLift, NatSBIDiagram.ι_colimit_map_assoc,
    NatSBIDiagram.ι_constant_colimit_iso, Category.comp_id]

private theorem mapped_leg (j : J) : NatSBIDiagram.ιColimit mappedFamily j ≫ mappedLift =
    mappedCocone.ι.app j := by
  rw [mappedLift, NatSBIDiagram.ι_colimit_map_assoc,
    NatSBIDiagram.ι_constant_colimit_iso, Category.comp_id]

private def vector : A 0 := Multiplicative.ofAdd (fun i =>
  if i = 0 then 2 else if i = 1 then 3 else 5)

private def sourcePoint : sourceColimit.HC 0 :=
  (NatSBIDiagram.ιColimit family (0 : J)).hcMap 0 vector
private def sourcePeriodPoint : sourceColimit.HC 2 :=
  (NatSBIDiagram.ιColimit family (0 : J)).hcMap 2 vector
private def sourceOrdinaryPoint : sourceColimit.H 0 :=
  (NatSBIDiagram.ιColimit family (0 : J)).hMap 0 vector
private def productPoint : mappedColimit.HC 0 :=
  (NatSBIDiagram.ιColimit mappedFamily (0 : J)).hcMap 0 (vector, vector)
private def productPeriodPoint : mappedColimit.HC 2 :=
  (NatSBIDiagram.ιColimit mappedFamily (0 : J)).hcMap 2 (vector, vector)
private def productOrdinaryPoint : mappedColimit.H 0 :=
  (NatSBIDiagram.ιColimit mappedFamily (0 : J)).hMap 0 (vector, vector)

private theorem mapped_value (n : ℕ) (x : (raw 0).HC n) :
    mappedLift.hcMap n ((NatSBIDiagram.ιColimit mappedFamily (0 : J)).hcMap n (x, x)) =
      (pad x, pad x) := by
  have h := congrArg (fun f => f.hcMap n) (mapped_leg (0 : J))
  have hv := ConcreteCategory.congr_hom h (x, x)
  change mappedLift.hcMap n ((NatSBIDiagram.ιColimit mappedFamily (0 : J)).hcMap n (x, x)) =
    (pad x, pad x) at hv
  exact hv

private theorem product_B : mappedLift.hMap 1 (mappedColimit.B 0 productPoint) =
    (pad (axis 0 2 vector), pad (axis 0 2 vector)) := by
  have hi := (NatSBIDiagram.ιColimit mappedFamily (0 : J)).B_naturality 0
  have h := ConcreteCategory.congr_hom hi (vector, vector)
  change (NatSBIDiagram.ιColimit mappedFamily (0 : J)).hMap 1
      (axis 0 2 vector, axis 0 2 vector) = mappedColimit.B 0 productPoint at h
  have hc := congrArg (fun f => f.hMap 1) (mapped_leg (0 : J))
  rw [← h]
  exact ConcreteCategory.congr_hom hc (axis 0 2 vector, axis 0 2 vector)

private theorem product_S : mappedLift.hcMap 0 (mappedColimit.S 0 productPeriodPoint) =
    (pad (axis 0 1 vector), pad (axis 0 1 vector)) := by
  have hi := (NatSBIDiagram.ιColimit mappedFamily (0 : J)).S_naturality 0
  have h := ConcreteCategory.congr_hom hi (vector, vector)
  change (NatSBIDiagram.ιColimit mappedFamily (0 : J)).hcMap 0
      (axis 0 1 vector, axis 0 1 vector) = mappedColimit.S 0 productPeriodPoint at h
  rw [← h]
  exact mapped_value 0 (axis 0 1 vector)

private theorem product_I : mappedLift.hcMap 0 (mappedColimit.I 0 productOrdinaryPoint) =
    (pad (axis 0 0 vector), pad (axis 0 0 vector)) := by
  have hi := (NatSBIDiagram.ιColimit mappedFamily (0 : J)).I_naturality 0
  have h := ConcreteCategory.congr_hom hi (vector, vector)
  change (NatSBIDiagram.ιColimit mappedFamily (0 : J)).hcMap 0
      (axis 0 0 vector, axis 0 0 vector) = mappedColimit.I 0 productOrdinaryPoint at h
  rw [← h]
  exact mapped_value 0 (axis 0 0 vector)

private abbrev coefficientHC (n : ℕ) :=
  preservesColimitIso doubling (family ⋙ NatSBIDiagram.evalHC n)
private abbrev coefficientH (n : ℕ) := preservesColimitIso doubling (family ⋙ NatSBIDiagram.evalH n)

private theorem coefficient_point : (coefficientHC 0).hom (sourcePoint, sourcePoint) =
    productPoint := by
  have h := ι_preservesColimitIso_hom (G := doubling)
    (F := family ⋙ NatSBIDiagram.evalHC 0) (0 : J)
  exact ConcreteCategory.congr_hom h (vector, vector)

private abbrev I := Fin 1
private def selector : I ⥤ J := (Functor.const I).obj last
private def toPoint : J ⥤ I := (Functor.const J).obj (0 : I)

private def selectorAdjunction : toPoint ⊣ selector :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun j i =>
        { toFun := fun _ => homOfLE (show j ≤ last from le_top)
          invFun := fun _ => homOfLE (Fin.zero_le i)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

private instance : selector.Final := Functor.final_of_adjunction selectorAdjunction
private instance : HasColimitsOfShape I C where
  has_colimit K := HasColimit.mk
    ⟨coconeOfDiagramTerminal (isTerminalTop : IsTerminal (0 : I)) K,
      colimitOfDiagramTerminal (isTerminalTop : IsTerminal (0 : I)) K⟩

private def cofinalPoint : colimit (selector ⋙ family ⋙ NatSBIDiagram.evalHC 0) :=
  colimit.ι (selector ⋙ family ⋙ NatSBIDiagram.evalHC 0) (0 : I) (pad vector)
private abbrev finalHC := Functor.Final.colimitIso selector (family ⋙ NatSBIDiagram.evalHC 0)

private theorem terminal_point :
    colimit.ι (family ⋙ NatSBIDiagram.evalHC 0) last (pad vector) = sourcePoint := by
  have h := ConcreteCategory.congr_hom
    (colimit.w (family ⋙ NatSBIDiagram.evalHC 0)
      (homOfLE (by decide : (0 : J) ≤ 1))) vector
  exact h

private theorem final_point : finalHC.hom cofinalPoint = sourcePoint := by
  have h := ConcreteCategory.congr_hom
    (Functor.Final.ι_colimitIso_hom selector (family ⋙ NatSBIDiagram.evalHC 0) (0 : I))
    (pad vector)
  exact h.trans terminal_point

private def missingCoordinate : A 1 := Multiplicative.ofAdd
  (fun j => if j = (3 : Fin 4) then 1 else 0)

example : ∀ x : A 0, pad x ≠ missingCoordinate := by
  intro x h
  have hv := congrArg (fun y => Multiplicative.toAdd y (3 : Fin 4)) h
  change (0 : ℤ) = 1 at hv
  exact (by decide : (0 : ℤ) ≠ 1) hv

example : Multiplicative.toAdd ((raw 0).I 0 vector) 0 = (2 : ℤ) := rfl
example : Multiplicative.toAdd ((raw 0).S 0 vector) 1 = (3 : ℤ) := rfl
example : Multiplicative.toAdd ((raw 0).B 0 vector) 2 = (5 : ℤ) := rfl

example : (raw 0).S 0 ≫ (raw 0).B 0 = 0 := (raw 0).S_comp_B 0
example : (raw 0).B 0 ≫ (raw 0).I 1 = 0 := (raw 0).B_comp_I 0
example : (raw 0).I 2 ≫ (raw 0).S 0 = 0 := (raw 0).I_comp_S 0

example : Multiplicative.toAdd (pad vector) 3 = (0 : ℤ) := rfl
example : (padSBI.hcMap 0 vector) = pad vector := rfl

example : ((NatSBIDiagram.mapFunctor doubling).obj (raw 0)).I 0 (vector, vector) =
    (axis 0 0 vector, axis 0 0 vector) := rfl

example : ((NatSBIDiagram.mapFunctor doubling).obj (raw 0)).S 0 (vector, vector) =
    (axis 0 1 vector, axis 0 1 vector) := rfl

example : ((NatSBIDiagram.mapFunctor doubling).obj (raw 0)).B 0 (vector, vector) =
    (axis 0 2 vector, axis 0 2 vector) := rfl

example : (coefficientHC 0).hom (sourcePoint, sourcePoint) = productPoint := coefficient_point

example : (coefficientH 1).hom
    (sourceColimit.B 0 sourcePoint, sourceColimit.B 0 sourcePoint) =
      mappedColimit.B 0 productPoint := by
  have h := (preservesColimitNatIso doubling).hom.naturality
    ((NatSBIDiagram.indexingFunctor.obj family).B 0)
  have hv := ConcreteCategory.congr_hom h (sourcePoint, sourcePoint)
  change (coefficientH 1).hom
      (sourceColimit.B 0 sourcePoint, sourceColimit.B 0 sourcePoint) =
    mappedColimit.B 0 ((coefficientHC 0).hom (sourcePoint, sourcePoint)) at hv
  rw [coefficient_point] at hv
  exact hv

example : finalHC.hom cofinalPoint = sourcePoint := final_point

example : finalHC.inv sourcePoint = cofinalPoint := by
  have h := ConcreteCategory.congr_hom finalHC.hom_inv_id cofinalPoint
  change finalHC.inv (finalHC.hom cofinalPoint) = cofinalPoint at h
  rw [final_point] at h
  exact h

example : mappedLift.hcMap 0 productPoint = (pad vector, pad vector) := mapped_value 0 vector

example : Multiplicative.toAdd (mappedLift.hMap 1 (mappedColimit.B 0 productPoint)).1 2 =
    (5 : ℤ) := by rw [product_B]; rfl

example : Multiplicative.toAdd (mappedLift.hcMap 0
    (mappedColimit.S 0 productPeriodPoint)).1 1 = (3 : ℤ) := by rw [product_S]; rfl

example : Multiplicative.toAdd (mappedLift.hcMap 0
    (mappedColimit.I 0 productOrdinaryPoint)).1 0 = (2 : ℤ) := by rw [product_I]; rfl

example : mappedColimit.B 0 productPoint ≠ 1 := by
  intro h
  have hv := congrArg (fun y => Multiplicative.toAdd (mappedLift.hMap 1 y).1 (2 : Fin 4)) h
  rw [product_B, map_one] at hv
  change (5 : ℤ) = 0 at hv
  exact (by decide : (5 : ℤ) ≠ 0) hv

example : mappedColimit.S 0 productPeriodPoint ≠ 1 := by
  intro h
  have hv := congrArg (fun y => Multiplicative.toAdd (mappedLift.hcMap 0 y).1 (1 : Fin 4)) h
  rw [product_S, map_one] at hv
  change (3 : ℤ) = 0 at hv
  exact (by decide : (3 : ℤ) ≠ 0) hv

example : mappedColimit.I 0 productOrdinaryPoint ≠ 1 := by
  intro h
  have hv := congrArg (fun y => Multiplicative.toAdd (mappedLift.hcMap 0 y).1 (0 : Fin 4)) h
  rw [product_I, map_one] at hv
  change (2 : ℤ) = 0 at hv
  exact (by decide : (2 : ℤ) ≠ 0) hv

end ZeroPreservingSBIValueTests
