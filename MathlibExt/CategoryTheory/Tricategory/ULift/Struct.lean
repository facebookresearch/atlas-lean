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

public import MathlibExt.CategoryTheory.Bicategory.ULift
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.Coherence
public import MathlibExt.CategoryTheory.Tricategory.Basic

/-!
# Independent lifting of the four tricategory structure universes

The hom bicategories lift all three cell dimensions, while the outer object
universe is lifted independently. The tensor is the original weak pseudofunctor
between the actual componentwise down and up maps. Its full comparison
isomorphisms are retained, and its compatibility with the chosen hom up maps is
an equality of complete pseudofunctor values.

This constructs `TricategoryStruct` only. Transporting the chosen associator and
unit adjoint equivalences, coherence modifications and tricategory axioms is
separate work.
-/

@[expose] public section

namespace CategoryTheory.TricategoryStruct

open Bicategory

/-- Lift all four universes, retaining genuine hom bicategories and the full weak tensor. -/
@[instance_reducible]
def universeLift.{x, w, v, u, xL, wL, vL, uL}
    (T : Type u) (t : TricategoryStruct.{x, w, v, u} T) :
    TricategoryStruct.{max x xL, max w wL, max v vL, max u uL} (ULift.{uL} T) := by
  let H (a b : ULift.{uL} T) : Type v := @Quiver.Hom T t.toQuiver a.down b.down
  let bH (a b : ULift.{uL} T) : Bicategory.{x, w} (H a b) :=
    @TricategoryStruct.homBicategory T t a.down b.down
  let LH (a b : ULift.{uL} T) : Type (max v vL) := ULift.{vL} (H a b)
  let bL (a b : ULift.{uL} T) : Bicategory.{max x xL, max w wL} (LH a b) :=
    Bicategory.universeLiftBicategory.{x, w, v, xL, wL, vL} (H a b) (bH a b)
  let U (a b : ULift.{uL} T) : @Pseudofunctor (H a b) (bH a b) (LH a b) (bL a b) :=
    Bicategory.universeLiftUp.{x, w, v, xL, wL, vL} (H a b) (bH a b)
  let D (a b : ULift.{uL} T) : @Pseudofunctor (LH a b) (bL a b) (H a b) (bH a b) :=
    Bicategory.universeLiftDown.{x, w, v, xL, wL, vL} (H a b) (bH a b)
  let tensor (a b c : ULift.{uL} T) :
      @Pseudofunctor (LH a b × LH b c)
        (@Bicategory.prod (LH a b) (bL a b) (LH b c) (bL b c)) (LH a c) (bL a c) :=
    let pL := @Bicategory.prod (LH a b) (bL a b) (LH b c) (bL b c)
    let p0 := @Bicategory.prod (H a b) (bH a b) (H b c) (bH b c)
    let DP := @Pseudofunctor.prodMap
      (LH a b) (bL a b) (LH b c) (bL b c) (H a b) (bH a b) (H b c) (bH b c)
      (D a b) (D b c)
    let K : @Pseudofunctor (H a b × H b c) p0 (H a c) (bH a c) :=
      @TricategoryStruct.comp' T t a.down b.down c.down
    let mid := @Pseudofunctor.comp (LH a b × LH b c) pL
      (H a b × H b c) p0 (H a c) (bH a c) DP K
    @Pseudofunctor.comp (LH a b × LH b c) pL (H a c) (bH a c)
      (LH a c) (bL a c) mid (U a c)
  exact {
    toQuiver := { Hom := LH }
    homBicategory := bL
    id' := fun a => ULift.up (@TricategoryStruct.id' T t a.down)
    comp' := fun {a b c} => tensor a b c }

/-- The actual four-axis tensor intertwines with the chosen hom up maps
as a complete native pseudofunctor value. -/
theorem universeLift_tensor_up.{x, w, v, u, xL, wL, vL, uL}
    (T : Type u) (t : TricategoryStruct.{x, w, v, u} T) (a b c : ULift.{uL} T) :
    let H (d e : ULift.{uL} T) := @Quiver.Hom T t.toQuiver d.down e.down
    let bH (d e : ULift.{uL} T) := @TricategoryStruct.homBicategory T t d.down e.down
    let LH (d e : ULift.{uL} T) := ULift.{vL} (H d e)
    let bL (d e : ULift.{uL} T) :=
      Bicategory.universeLiftBicategory.{x, w, v, xL, wL, vL} (H d e) (bH d e)
    let U (d e : ULift.{uL} T) :=
      Bicategory.universeLiftUp.{x, w, v, xL, wL, vL} (H d e) (bH d e)
    let P0 := H a b × H b c
    let PL := LH a b × LH b c
    let p0 := @Bicategory.prod (H a b) (bH a b) (H b c) (bH b c)
    let pL := @Bicategory.prod (LH a b) (bL a b) (LH b c) (bL b c)
    let UP := @Pseudofunctor.prodMap
      (H a b) (bH a b) (H b c) (bH b c) (LH a b) (bL a b) (LH b c) (bL b c)
      (U a b) (U b c)
    let K := @TricategoryStruct.comp' T t a.down b.down c.down
    let KL := @TricategoryStruct.comp' (ULift.{uL} T)
      (universeLift.{x, w, v, u, xL, wL, vL, uL} T t) a b c
    @Pseudofunctor.comp P0 p0 PL pL (LH a c) (bL a c) UP KL =
      @Pseudofunctor.comp P0 p0 (H a c) (bH a c) (LH a c) (bL a c) K (U a c) := by
  let H (d e : ULift.{uL} T) := @Quiver.Hom T t.toQuiver d.down e.down
  let bH (d e : ULift.{uL} T) := @TricategoryStruct.homBicategory T t d.down e.down
  let LH (d e : ULift.{uL} T) := ULift.{vL} (H d e)
  let bL (d e : ULift.{uL} T) :=
    Bicategory.universeLiftBicategory.{x, w, v, xL, wL, vL} (H d e) (bH d e)
  let U (d e : ULift.{uL} T) : @Pseudofunctor (H d e) (bH d e) (LH d e) (bL d e) :=
    Bicategory.universeLiftUp.{x, w, v, xL, wL, vL} (H d e) (bH d e)
  let D (d e : ULift.{uL} T) : @Pseudofunctor (LH d e) (bL d e) (H d e) (bH d e) :=
    Bicategory.universeLiftDown.{x, w, v, xL, wL, vL} (H d e) (bH d e)
  let P0 := H a b × H b c
  let PL := LH a b × LH b c
  let p0 := @Bicategory.prod (H a b) (bH a b) (H b c) (bH b c)
  let pL := @Bicategory.prod (LH a b) (bL a b) (LH b c) (bL b c)
  let : Bicategory.{x, w} P0 := p0
  let : Bicategory.{max x xL, max w wL} PL := pL
  let : Bicategory.{x, w} (H a c) := bH a c
  let : Bicategory.{max x xL, max w wL} (LH a c) := bL a c
  let UP : @Pseudofunctor P0 p0 PL pL := @Pseudofunctor.prodMap
    (H a b) (bH a b) (H b c) (bH b c) (LH a b) (bL a b) (LH b c) (bL b c)
    (U a b) (U b c)
  let DP : @Pseudofunctor PL pL P0 p0 := @Pseudofunctor.prodMap
    (LH a b) (bL a b) (LH b c) (bL b c) (H a b) (bH a b) (H b c) (bH b c)
    (D a b) (D b c)
  let K : @Pseudofunctor P0 p0 (H a c) (bH a c) :=
    @TricategoryStruct.comp' T t a.down b.down c.down
  have hAB := Bicategory.universeLiftUp_comp_down.{x, w, v, xL, wL, vL}
    (H a b) (bH a b)
  have hBC := Bicategory.universeLiftUp_comp_down.{x, w, v, xL, wL, vL}
    (H b c) (bH b c)
  dsimp only at hAB hBC
  have hProdComp :
      UP.comp DP = @Pseudofunctor.prodMap
        (H a b) (bH a b) (H b c) (bH b c) (H a b) (bH a b) (H b c) (bH b c)
        (@Pseudofunctor.comp (H a b) (bH a b) (LH a b) (bL a b) (H a b) (bH a b)
          (U a b) (D a b))
        (@Pseudofunctor.comp (H b c) (bH b c) (LH b c) (bL b c) (H b c) (bH b c)
          (U b c) (D b c)) :=
    @Pseudofunctor.prodMap_comp
      (H a b) (bH a b) (LH a b) (bL a b) (H a b) (bH a b)
      (H b c) (bH b c) (LH b c) (bL b c) (H b c) (bH b c)
      (U a b) (D a b) (U b c) (D b c)
  have hPair := congrArg₂
    (fun (F : @Pseudofunctor (H a b) (bH a b) (H a b) (bH a b))
      (G : @Pseudofunctor (H b c) (bH b c) (H b c) (bH b c)) =>
      @Pseudofunctor.prodMap
        (H a b) (bH a b) (H b c) (bH b c) (H a b) (bH a b) (H b c) (bH b c) F G)
    hAB hBC
  have hProdId :
      @Pseudofunctor.prodMap
        (H a b) (bH a b) (H b c) (bH b c) (H a b) (bH a b) (H b c) (bH b c)
        (@Pseudofunctor.id (H a b) (bH a b)) (@Pseudofunctor.id (H b c) (bH b c)) =
      @Pseudofunctor.id P0 p0 := by
    refine Pseudofunctor.ext' rfl
      (fun _ => heq_of_eq (Iso.ext ?_)) (fun _ _ => heq_of_eq (Iso.ext ?_))
    · exact Prod.ext rfl rfl
    · exact Prod.ext rfl rfl
  have hUPDP : UP.comp DP = @Pseudofunctor.id P0 p0 :=
    hProdComp.trans (hPair.trans hProdId)
  -- This is the actual existing Struct projection, not a new tensor definition.
  change UP.comp ((DP.comp K).comp (U a c)) = K.comp (U a c)
  rw [← Pseudofunctor.comp_assoc, ← Pseudofunctor.comp_assoc, hUPDP,
    Pseudofunctor.id_comp']

end CategoryTheory.TricategoryStruct
