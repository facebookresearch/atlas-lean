/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PDivisibleCartierGroupMaps

/-! # Functoriality of Cartier dual towers -/

public noncomputable section
namespace MathlibExt.AlgebraicGeometry.PDivisibleCartierGroupMaps
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open PDivisibleGroupSchemes PDivisibleCartierTowerModels
open MathlibExt.FiniteLocallyFreeCommAffineGroupSchemeCat
open scoped CategoryTheory.MonObj
variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
  {G H : PDivisibleGroup (Spec (.of R)) p} (f : PDivisibleGroupMaps.Hom p G H)
attribute [local instance] PDivisibleGroupMaps.Hom.group

open CategoryTheory

private theorem division_square_of_mono {C : Type*} [Category C]
    {Gn Gm Hn Hm : C} (iG : Gn ⟶ Gm) (iH : Hn ⟶ Hm) [Mono iH]
    (qG : Gm ⟶ Gn) (qH : Hm ⟶ Hn) (fn : Gn ⟶ Hn) (fm : Gm ⟶ Hm)
    (pnG : Gm ⟶ Gm) (pnH : Hm ⟶ Hm)
    (hi : iG ≫ fm = fn ≫ iH) (hG : qG ≫ iG = pnG) (hH : qH ≫ iH = pnH)
    (hp : pnG ≫ fm = fm ≫ pnH) : qG ≫ fn = fm ≫ qH := by
  apply (cancel_mono iH).1
  calc
    (qG ≫ fn) ≫ iH = qG ≫ (iG ≫ fm) := by rw [Category.assoc, hi]
    _ = pnG ≫ fm := by rw [← Category.assoc, hG]
    _ = fm ≫ pnH := hp
    _ = (fm ≫ qH) ≫ iH := by rw [Category.assoc, hH]

private theorem divide_natural (k n : ℕ) :
    G.divide k n ≫ f.levels.app n = f.levels.app (k + n) ≫ H.divide k n := by
  let j : n ⟶ k + n := homOfLE (Nat.le_add_left n k)
  have hi := f.levels.naturality j
  have hp : multiply (Spec (.of R)) (G.levels.obj (k+n)) (p^k) ≫ f.levels.app (k+n) =
      f.levels.app (k+n) ≫ multiply (Spec (.of R)) (H.levels.obj (k+n)) (p^k) := by
    simp only [multiply, MonObj.pow_comp, MonObj.comp_pow, Category.id_comp, Category.comp_id]
  let : IsClosedImmersion (H.levels.map j).left := H.closed (Nat.le_add_left n k)
  let : Mono (H.levels.map j) := ⟨by
    intro Z a b hab
    ext1
    apply (cancel_mono (H.levels.map j).left).1
    exact congrArg (fun t : Z ⟶ H.levels.obj (k+n) => t.left) hab⟩
  exact division_square_of_mono (G.levels.map j) (H.levels.map j)
    (G.divide k n) (H.divide k n) (f.levels.app n) (f.levels.app (k+n)) _ _ hi
    (G.factor k n) (H.factor k n) hp

private theorem divisionBetween_natural (n m : ℕ) (h : n ≤ m) :
    divisionBetween (G := G) n m h ≫ f.levels.app n =
      f.levels.app m ≫ divisionBetween (G := H) n m h := by
  let j : m ⟶ m - n + n := homOfLE (Nat.sub_add_cancel h).symm.le
  change (G.levels.map j ≫ G.divide (m-n) n) ≫ f.levels.app n =
    f.levels.app m ≫ (H.levels.map j ≫ H.divide (m-n) n)
  rw [Category.assoc, divide_natural p R f, ← Category.assoc, f.levels.naturality j,
    Category.assoc]

private theorem finiteDivisionBetween_natural (n m : ℕ) (h : n ≤ m) :
    finiteDivisionBetween (G := G) n m h ≫ finiteMap p R f n =
      finiteMap p R f m ≫ finiteDivisionBetween (G := H) n m h := by
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  apply Grp.hom_ext
  exact divisionBetween_natural p R f n m h

private theorem dualTransition_natural (n m : ℕ) (h : n ≤ m) :
    dualTransition p R H n m h ≫ finiteDualMap p R f m =
      finiteDualMap p R f n ≫ dualTransition p R G n m h := by
  unfold dualTransition finiteDualMap
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg ((cartierDualFunctor R).map)
  exact congrArg Quiver.Hom.op (finiteDivisionBetween_natural p R f n m h).symm

variable (DG : CartierDualTower p R G) (DH : CartierDualTower p R H)

private def dualComponent (n : ℕ) : finiteLevel p R DH.group n ⟶ finiteLevel p R DG.group n :=
  (DH.finiteIso n).hom ≫ finiteDualMap p R f n ≫ (DG.finiteIso n).inv

private theorem dualComponent_spec (n : ℕ) :
    dualComponent p R f DG DH n ≫ (DG.finiteIso n).hom =
      (DH.finiteIso n).hom ≫ finiteDualMap p R f n := by
  simp [dualComponent]

private theorem dualComponent_natural (n m : ℕ) (h : n ≤ m) :
    finiteInclusion (G := DH.group) n m h ≫ dualComponent p R f DG DH m =
      dualComponent p R f DG DH n ≫ finiteInclusion (G := DG.group) n m h := by
  apply (cancel_mono (DG.finiteIso m).hom).1
  calc
    _ = finiteInclusion (G := DH.group) n m h ≫
        (DH.finiteIso m).hom ≫ finiteDualMap p R f m := by
          rw [Category.assoc, dualComponent_spec]
    _ = (DH.finiteIso n).hom ≫ dualTransition p R H n m h ≫ finiteDualMap p R f m := by
          rw [← Category.assoc, DH.inclusions, Category.assoc]
    _ = (DH.finiteIso n).hom ≫ finiteDualMap p R f n ≫ dualTransition p R G n m h := by
          rw [dualTransition_natural]
    _ = (dualComponent p R f DG DH n ≫ (DG.finiteIso n).hom) ≫ dualTransition p R G n m h := by
          rw [dualComponent_spec, Category.assoc]
    _ = _ := by rw [Category.assoc, Category.assoc, DG.inclusions]

end MathlibExt.AlgebraicGeometry.PDivisibleCartierGroupMaps

namespace WantedExt.AlgebraicGeometry.PDivisibleCartierGroupMaps

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry PDivisibleGroupSchemes PDivisibleCartierTowerModels
open MathlibExt.AlgebraicGeometry.PDivisibleCartierGroupMaps
open scoped CategoryTheory.MonObj

/-- The map on Cartier dual towers induced contravariantly by a map of the original groups. -/
noncomputable def cartierDualTowerMap (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    (G H : PDivisibleGroup (Spec (.of R)) p) (f : PDivisibleGroupMaps.Hom p G H)
    (DG : CartierDualTower p R G) (DH : CartierDualTower p R H) : DualHom p R f DG DH where
  hom := {
    levels := {
      app := fun n => (dualComponent p R f DG DH n).hom.hom.hom.hom
      naturality := by
        intro n m j
        have h := dualComponent_natural p R f DG DH n m (leOfHom j)
        have hj : homOfLE (leOfHom j) = j := Subsingleton.elim _ _
        have e := congrArg (fun u : finiteLevel p R DH.group n ⟶ finiteLevel p R DG.group m =>
          u.hom.hom.hom.hom) h
        change DH.group.levels.map (homOfLE (leOfHom j)) ≫ _ =
          _ ≫ DG.group.levels.map (homOfLE (leOfHom j)) at e
        simpa only [hj] using e }
    group := fun n => by
      change IsMonHom (dualComponent p R f DG DH n).hom.hom.hom.hom
      infer_instance }
  finite := fun n => dualComponent_spec p R f DG DH n

end WantedExt.AlgebraicGeometry.PDivisibleCartierGroupMaps
