/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.RelativeCellComplex.AttachCells

/-!
# Comparing the two original attaching cofans

An index map and its label equations induce maps of the original chosen
cofans, not a new coproduct presentation. They commute with the coproduct
of the generating arrows. Compatibility with the attaching stage maps
can be checked on each of the actual cofan injections.
-/

@[expose] public section

open CategoryTheory Limits

namespace HomotopicalAlgebra.AttachCells.OriginalCofanComparison

universe u v t w w'

variable {C : Type u} [Category.{v} C] {I : Type t} {A B : I → C}
  {g : ∀ i, A i ⟶ B i}
  {P Q P' Q' : C} {f : P ⟶ Q} {f' : P' ⟶ Q'}
  (a : AttachCells.{w} g f) (b : AttachCells.{w'} g f')
  (indices : a.ι → b.ι) (labels : ∀ i, a.π i = b.π (indices i))

/-- The induced map on the original source cofan points. -/
def source : a.cofan₁.pt ⟶ b.cofan₁.pt :=
  a.isColimit₁.desc (Cofan.mk b.cofan₁.pt
    (fun i => eqToHom (congrArg A (labels i)) ≫ b.cofan₁.inj (indices i)))

/-- The induced map on the original target cofan points. -/
def target : a.cofan₂.pt ⟶ b.cofan₂.pt :=
  a.isColimit₂.desc (Cofan.mk b.cofan₂.pt
    (fun i => eqToHom (congrArg B (labels i)) ≫ b.cofan₂.inj (indices i)))

/-- The source comparison reads back the exact given index and label. -/
theorem source_inj (i : a.ι) :
    a.cofan₁.inj i ≫ source a b indices labels =
      eqToHom (congrArg A (labels i)) ≫ b.cofan₁.inj (indices i) :=
  a.isColimit₁.fac _ (Discrete.mk i)

/-- The target comparison reads back the exact given index and label. -/
theorem target_inj (i : a.ι) :
    a.cofan₂.inj i ≫ target a b indices labels =
      eqToHom (congrArg B (labels i)) ≫ b.cofan₂.inj (indices i) :=
  a.isColimit₂.fac _ (Discrete.mk i)

private theorem generator_congr {i j : I} (h : i = j) :
    g i ≫ eqToHom (congrArg B h) = eqToHom (congrArg A h) ≫ g j := by
  subst j
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The original two cofan comparisons commute with the coproduct generator maps. -/
theorem attachingMap_square :
    a.m ≫ target a b indices labels = source a b indices labels ≫ b.m := by
  apply Cofan.IsColimit.hom_ext a.isColimit₁
  intro i
  let x := a.cofan₁.inj i
  let y := a.cofan₂.inj i
  let x' := b.cofan₁.inj (indices i)
  let y' := b.cofan₂.inj (indices i)
  let fromSource := eqToHom (congrArg A (labels i))
  let fromTarget := eqToHom (congrArg B (labels i))
  let ms := source a b indices labels
  let mt := target a b indices labels
  have hx : x ≫ ms = fromSource ≫ x' := source_inj a b indices labels i
  have hy : y ≫ mt = fromTarget ≫ y' := target_inj a b indices labels i
  have hi : g (a.π i) ≫ fromTarget = fromSource ≫ g (b.π (indices i)) :=
    generator_congr (g := g) (labels i)
  have left : x ≫ a.m ≫ mt = g (a.π i) ≫ fromTarget ≫ y' :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ mt) (a.hm i)).trans
        ((Category.assoc _ _ _).trans (congrArg (fun m => g (a.π i) ≫ m) hy)))
  have right : x ≫ ms ≫ b.m = fromSource ≫ g (b.π (indices i)) ≫ y' :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ b.m) hx).trans
        ((Category.assoc _ _ _).trans (congrArg (fun m => fromSource ≫ m) (b.hm _))))
  exact left.trans (((Category.assoc _ _ _).symm.trans
    ((congrArg (fun m => m ≫ y') hi).trans (Category.assoc _ _ _))).trans right.symm)

/-- The source-stage square follows from the exact attaching-domain squares. -/
theorem sourceStage_square (left : P ⟶ P')
    (h : ∀ i, (a.cofan₁.inj i ≫ a.g₁) ≫ left =
      eqToHom (congrArg A (labels i)) ≫ b.cofan₁.inj (indices i) ≫ b.g₁) :
    a.g₁ ≫ left = source a b indices labels ≫ b.g₁ := by
  apply Cofan.IsColimit.hom_ext a.isColimit₁
  intro i
  exact (Category.assoc _ _ _).symm.trans ((h i).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ b.g₁) (source_inj a b indices labels i).symm).trans
        (Category.assoc _ _ _))))

/-- The successor-stage square follows from the exact characteristic-cell squares. -/
theorem targetStage_square (right : Q ⟶ Q')
    (h : ∀ i, a.cell i ≫ right = eqToHom (congrArg B (labels i)) ≫ b.cell (indices i)) :
    a.g₂ ≫ right = target a b indices labels ≫ b.g₂ := by
  apply Cofan.IsColimit.hom_ext a.isColimit₂
  intro i
  exact (Category.assoc _ _ _).symm.trans ((h i).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ b.g₂) (target_inj a b indices labels i).symm).trans
        (Category.assoc _ _ _))))

/-- If the actual target successor is monic, the target square determines the source square. -/
theorem sourceStage_of_mono [Mono f'] (left : P ⟶ P') (right : Q ⟶ Q')
    (step : f ≫ right = left ≫ f')
    (cell : a.g₂ ≫ right = target a b indices labels ≫ b.g₂) :
    a.g₁ ≫ left = source a b indices labels ≫ b.g₁ := by
  apply (cancel_mono f').1
  calc
    _ = a.g₁ ≫ (left ≫ f') := Category.assoc _ _ _
    _ = a.g₁ ≫ f ≫ right := congrArg (fun leg => a.g₁ ≫ leg) step.symm
    _ = (a.g₁ ≫ f) ≫ right := (Category.assoc _ _ _).symm
    _ = (a.m ≫ a.g₂) ≫ right := congrArg (fun leg => leg ≫ right) a.isPushout.w
    _ = a.m ≫ (a.g₂ ≫ right) := Category.assoc _ _ _
    _ = a.m ≫ target a b indices labels ≫ b.g₂ := congrArg (fun leg => a.m ≫ leg) cell
    _ = (a.m ≫ target a b indices labels) ≫ b.g₂ := (Category.assoc _ _ _).symm
    _ = (source a b indices labels ≫ b.m) ≫ b.g₂ :=
      congrArg (fun leg => leg ≫ b.g₂) (attachingMap_square a b indices labels)
    _ = source a b indices labels ≫ (b.m ≫ b.g₂) := Category.assoc _ _ _
    _ = source a b indices labels ≫ b.g₁ ≫ f' :=
      congrArg (fun leg => source a b indices labels ≫ leg) b.isPushout.w.symm
    _ = _ := (Category.assoc _ _ _).symm

end HomotopicalAlgebra.AttachCells.OriginalCofanComparison
