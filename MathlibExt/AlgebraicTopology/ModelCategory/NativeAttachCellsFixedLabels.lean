/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.RelativeCellComplex.AttachCells
public import MathlibExt.AlgebraicTopology.ModelCategory.FixedLabelAttachments

/-!
# Fixed labels for the original native attachment occurrences

The fibre over a generating label contains precisely the original native
occurrences with that label. Reindexing the original two cofans along these
fibres preserves their full universal properties, the original pushout,
and each boundary and cell map, including its explicit label cast.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
universe u v w wK wL
open CategoryTheory Limits
namespace HomotopicalAlgebra.NativeAttachCellsFixedLabels
open FixedLabelAttachments

variable {C : Type u} [Category.{v} C] {K : Type wK} {A B : K → C}
  {g : ∀ k, A k ⟶ B k} {X Y : C} {p : X ⟶ Y} (c : AttachCells.{w} g p)

/-- A fixed-label fibre retains the original native occurrence and its whole label equality. -/
def family (k : K) := {i : c.ι // c.π i = k}

/-- The fixed-label fibres enumerate every original native occurrence exactly once. -/
def occurrenceEquiv : (Σ k, family c k) ≃ c.ι where
  toFun x := x.2.1
  invFun i := ⟨c.π i, ⟨i, rfl⟩⟩
  left_inv x := by
    rcases x with ⟨k, i, h⟩
    cases h
    rfl
  right_inv i := rfl

def cofan (H : K → C) (v : Cofan (fun i : c.ι => H (c.π i))) :
    Cofan (fun x : Σ k, family c k => H x.1) :=
  Cofan.mk v.pt (fun x => eqToHom (congrArg H x.2.2.symm) ≫ v.inj x.2.1)

def unlabelCofan (H : K → C)
    (s : Cofan (fun x : Σ k, family c k => H x.1)) : Cofan (fun i : c.ι => H (c.π i)) :=
  Cofan.mk s.pt (fun i => s.inj ⟨c.π i, ⟨i, rfl⟩⟩)

def cofanIsColimit (H : K → C) (v : Cofan (fun i : c.ι => H (c.π i)))
    (hv : IsColimit v) : IsColimit (cofan c H v) :=
  Cofan.IsColimit.mk _ (fun s => hv.desc (unlabelCofan c H s))
    (by
      intro s x
      rcases x with ⟨k, i, h⟩
      cases h
      change (eqToHom (rfl : H (c.π i) = H (c.π i)) ≫ v.inj i) ≫
        hv.desc (unlabelCofan c H s) = _
      rw [eqToHom_refl, Category.id_comp]
      exact hv.fac _ (Discrete.mk i))
    (by
      intro s m hm
      apply hv.hom_ext
      intro i
      obtain ⟨i⟩ := i
      have h := hm ⟨c.π i, ⟨i, rfl⟩⟩
      change (eqToHom (rfl : H (c.π i) = H (c.π i)) ≫ v.inj i) ≫ m = _ at h
      rw [eqToHom_refl, Category.id_comp] at h
      exact h.trans (hv.fac (unlabelCofan c H s) (Discrete.mk i)).symm)

private theorem generator_cast (k : K) (i : c.ι) (h : c.π i = k) :
    eqToHom (congrArg A h.symm) ≫ g (c.π i) = g k ≫ eqToHom (congrArg B h.symm) := by
  cases h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The fixed-label attachment keeps the original two cofan points, pushout and endpoint maps. -/
def fixedAttachment : Attachment g (family c) X where
  point := Y
  sourceCofan := cofan c A c.cofan₁
  targetCofan := cofan c B c.cofan₂
  sourceIsColimit := cofanIsColimit c A c.cofan₁ c.isColimit₁
  targetIsColimit := cofanIsColimit c B c.cofan₂ c.isColimit₂
  boundary := c.g₁
  left := c.m
  left_inj k i := by
    change (eqToHom (congrArg A i.2.symm) ≫ c.cofan₁.inj i.1) ≫ c.m =
      g k ≫ (eqToHom (congrArg B i.2.symm) ≫ c.cofan₂.inj i.1)
    rw [Category.assoc, c.hm, ← Category.assoc,
      generator_cast c k i.1 i.2, Category.assoc]
  root := p
  target := c.g₂
  isPushout := c.isPushout

/-- Each fixed-label boundary retains the original native boundary with its exact source cast. -/
theorem boundaryAt (k : K) (i : family c k) :
    (fixedAttachment c).boundaryAt k i =
      eqToHom (congrArg A i.2.symm) ≫ (c.cofan₁.inj i.1 ≫ c.g₁) :=
  Category.assoc _ _ _

/-- Each fixed-label cell retains the original native cell with its exact codomain cast. -/
theorem cellAt (k : K) (i : family c k) :
    (fixedAttachment c).cellAt k i = eqToHom (congrArg B i.2.symm) ≫ c.cell i.1 :=
  Category.assoc _ _ _

/-- The fibre containing a given original occurrence reads back to its whole original cell map. -/
theorem original_cell (i : c.ι) :
    (fixedAttachment c).cellAt (c.π i) ⟨i, rfl⟩ = c.cell i := by
  have hi := cellAt c (c.π i) (⟨i, rfl⟩ : family c (c.π i))
  simp only [eqToHom_refl, Category.id_comp] at hi
  exact hi

section NativeOutput
variable {L : K → Type wL} (T : Attachment g L X)

/-- A fixed-label attachment keeps the same native cofans and generating maps. -/
def native : AttachCells.{max wK wL} g T.root where
  ι := Σ k, L k
  π := Sigma.fst
  cofan₁ := T.sourceCofan
  cofan₂ := T.targetCofan
  isColimit₁ := T.sourceIsColimit
  isColimit₂ := T.targetIsColimit
  m := T.left
  hm i := T.left_inj i.1 i.2
  g₁ := T.boundary
  g₂ := T.target
  isPushout := T.isPushout

variable [Small.{w} (Σ k, L k)]

/-- Small original labels give the same native batch in the unchanged working universe. -/
def smallNative : AttachCells.{w} g T.root :=
  (native T).reindex (equivShrink.{w} (Σ k, L k)).symm

/-- The working-universe batch retains the exact original generating label. -/
theorem smallNative_label (i : Shrink.{w} (Σ k, L k)) :
    (smallNative T).π i = ((equivShrink.{w} (Σ k, L k)).symm i).1 := rfl

/-- The working-universe batch retains the exact original fixed-label cell map. -/
theorem smallNative_cell (i : Shrink.{w} (Σ k, L k)) :
    (smallNative T).cell i = T.cellAt ((equivShrink.{w} (Σ k, L k)).symm i).1
      ((equivShrink.{w} (Σ k, L k)).symm i).2 := rfl

end NativeOutput
end HomotopicalAlgebra.NativeAttachCellsFixedLabels
