/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.UnderFreeImageCellComplex

/-!
# Original characteristic maps of a free-image history under a fixed object

Read the original dependent occurrence of each lifted cell. Its attaching and characteristic maps
use the same free functor and the counit at the actual stages and whole endpoint.
-/

@[expose] public section

noncomputable section

universe w o t v u

open CategoryTheory Limits

namespace HomotopicalAlgebra.UnderFreeImageCellComplex

variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C] {D : C}
  {J : Type o} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  {α : J → Type t} {A B : (j : J) → α j → C}
  {g : (j : J) → (k : α j) → A j k ⟶ B j k}
  {U V : Under D} {f : U ⟶ V} (c : RelativeCellComplex.{w} g f.right)

/-- Read the original occurrence, with no selection by generator label. -/
@[implicit_reducible]
def baseOccurrence (z : (history c).Cells) : c.Cells := (cellsEquiv c).symm z

/-- The original tuple is read back at the same stage and dependent index. -/
theorem baseOccurrence_tuple (z : (history c).Cells) :
    baseOccurrence c z = ⟨z.j, z.hj, z.k⟩ := rfl

/-- The original dependent generator label is retained exactly. -/
theorem baseOccurrence_label (z : (history c).Cells) : (baseOccurrence c z).i = z.i := rfl

/-- The forward occurrence chart recovers the given lifted occurrence. -/
theorem lift_baseOccurrence (z : (history c).Cells) :
    cellsEquiv c (baseOccurrence c z) = z := (cellsEquiv c).apply_symm_apply z

/-- The inverse occurrence chart recovers the given original base occurrence. -/
theorem baseOccurrence_lift (a : c.Cells) :
    baseOccurrence c (cellsEquiv c a) = a := (cellsEquiv c).symm_apply_apply a

/-- The original source-cofan leg of the base occurrence. -/
@[implicit_reducible]
def baseAttaching (a : c.Cells) : A a.j a.i ⟶ c.F.obj a.j :=
  (c.attachCells a.j a.hj).cofan₁.inj a.k ≫ (c.attachCells a.j a.hj).g₁

/-- The source-cofan leg of the lifted occurrence in the actual original stage. -/
@[implicit_reducible]
def attaching (z : (history c).Cells) :
    (Under.costar D).obj (A z.j z.i) ⟶ (history c).F.obj z.j :=
  ((history c).attachCells z.j z.hj).cofan₁.inj z.k ≫ ((history c).attachCells z.j z.hj).g₁

/-- The target-cofan leg of the lifted occurrence in the actual successor stage. -/
@[implicit_reducible]
def characteristic (z : (history c).Cells) :
    (Under.costar D).obj (B z.j z.i) ⟶ (history c).F.obj (Order.succ z.j) :=
  ((history c).attachCells z.j z.hj).cell z.k

private theorem map_comp_counit {P Q : C} {Z : Under D} (a : P ⟶ Q) (b : Q ⟶ Z.right) :
    (Under.costar D).map a ≫
      ((Under.costar D).map b ≫ (Under.costarAdjForget D).counit.app Z) =
      (Under.costar D).map (a ≫ b) ≫ (Under.costarAdjForget D).counit.app Z :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (fun k => k ≫ (Under.costarAdjForget D).counit.app Z)
      ((Under.costar D).map_comp a b).symm)

/-- The attaching map is the actual free image of the base source leg followed by the counit. -/
theorem attaching_eq (z : (history c).Cells) :
    attaching c z = (Under.costar D).map (baseAttaching c (baseOccurrence c z)) ≫
      (Under.costarAdjForget D).counit.app ((history c).F.obj z.j) := by
  let I := c.attachCells z.j z.hj
  let ε := (Under.costarAdjForget D).counit.app ((history c).F.obj z.j)
  change (Under.costar D).map (I.cofan₁.inj z.k) ≫ ((Under.costar D).map I.g₁ ≫ ε) =
    (Under.costar D).map (I.cofan₁.inj z.k ≫ I.g₁) ≫ ε
  exact map_comp_counit (Z := (history c).F.obj z.j) (I.cofan₁.inj z.k) I.g₁

/-- The characteristic map uses the base target-cofan leg and the actual successor counit. -/
theorem characteristic_eq (z : (history c).Cells) :
    characteristic c z = (Under.costar D).map ((c.attachCells z.j z.hj).cell z.k) ≫
      (Under.costarAdjForget D).counit.app ((history c).F.obj (Order.succ z.j)) := by
  let I := c.attachCells z.j z.hj
  let ε := (Under.costarAdjForget D).counit.app ((history c).F.obj (Order.succ z.j))
  change (Under.costar D).map (I.cofan₂.inj z.k) ≫ ((Under.costar D).map I.g₂ ≫ ε) =
    (Under.costar D).map (I.cofan₂.inj z.k ≫ I.g₂) ≫ ε
  exact map_comp_counit (Z := (history c).F.obj (Order.succ z.j)) (I.cofan₂.inj z.k) I.g₂

/-- The actual original generator and successor give the lifted cell's commutative square. -/
theorem attaching_characteristic (z : (history c).Cells) :
    attaching c z ≫ (history c).F.map (homOfLE (Order.le_succ z.j)) =
      (Under.costar D).map (g z.j z.i) ≫ characteristic c z := by
  let I := (history c).attachCells z.j z.hj
  change (I.cofan₁.inj z.k ≫ I.g₁) ≫ (history c).F.map (homOfLE (Order.le_succ z.j)) =
    (Under.costar D).map (g z.j z.i) ≫ (I.cofan₂.inj z.k ≫ I.g₂)
  rw [Category.assoc, I.isPushout.w, ← Category.assoc, I.hm, Category.assoc]
  rfl

/-- The whole geometric cell uses the original base cell and the counit of the supplied target. -/
theorem cell_eq (z : (history c).Cells) :
    z.ι = (Under.costar D).map (baseOccurrence c z).ι ≫
      (Under.costarAdjForget D).counit.app V := by
  let F := Under.costar D
  let ε := (Under.costarAdjForget D).counit
  let Y := (history c).F.obj (Order.succ z.j)
  let leg : Y ⟶ V := (history c).incl.app (Order.succ z.j)
  let b : B z.j z.i ⟶ Y.right := (c.attachCells z.j z.hj).cell z.k
  change characteristic c z ≫ leg = _
  calc
    _ = (F.map b ≫ ε.app Y) ≫ leg :=
      congrArg (fun m => m ≫ leg) (characteristic_eq c z)
    _ = F.map b ≫ (ε.app Y ≫ leg) := Category.assoc _ _ _
    _ = F.map b ≫ (F.map leg.right ≫ ε.app V) :=
      congrArg (fun m => F.map b ≫ m) (ε.naturality leg).symm
    _ = _ := map_comp_counit b leg.right

private theorem free_counit_right {Z : Under D} {W : C} (b : W ⟶ Z.right) :
    ((Under.costar D).map b ≫ (Under.costarAdjForget D).counit.app Z).right =
      coprod.desc Z.hom b := by
  let l := (Under.costar D).map b ≫ (Under.costarAdjForget D).counit.app Z
  apply coprod.hom_ext
  · calc
      coprod.inl ≫ l.right = ((Under.costar D).obj W).hom ≫ l.right :=
        congrArg (fun m => m ≫ l.right) (UnderFreeImageAttachCells.costar_root D W).symm
      _ = Z.hom := Under.w l
      _ = _ := (coprod.inl_desc _ _).symm
  · calc
      coprod.inr ≫ l.right = b ≫
          (coprod.inr ≫ ((Under.costarAdjForget D).counit.app Z).right) :=
        UnderFreeImageAttachCells.inr_costarMap_comp D b _
      _ = b ≫ 𝟙 _ := congrArg (fun m => b ≫ m) (UnderFreeImageAttachCells.inr_costarCounit D Z)
      _ = b := Category.comp_id _
      _ = _ := (coprod.inr_desc _ _).symm

/-- The source carrier reads the stage root and the original base attaching map. -/
theorem attaching_right (z : (history c).Cells) :
    (attaching c z).right = coprod.desc ((history c).F.obj z.j).hom
      (baseAttaching c (baseOccurrence c z)) :=
  (congrArg (fun m => m.right) (attaching_eq c z)).trans (free_counit_right _)

/-- The successor carrier reads the successor root and the original base characteristic map. -/
theorem characteristic_right (z : (history c).Cells) :
    (characteristic c z).right = coprod.desc ((history c).F.obj (Order.succ z.j)).hom
      ((c.attachCells z.j z.hj).cell z.k) :=
  (congrArg (fun m => m.right) (characteristic_eq c z)).trans (free_counit_right _)

/-- Both coprojections of the whole cell are fixed by the literal target and base cell maps. -/
theorem cell_right (z : (history c).Cells) :
    z.ι.right = coprod.desc V.hom (baseOccurrence c z).ι :=
  (congrArg (fun m => m.right) (cell_eq c z)).trans (free_counit_right _)

end HomotopicalAlgebra.UnderFreeImageCellComplex
