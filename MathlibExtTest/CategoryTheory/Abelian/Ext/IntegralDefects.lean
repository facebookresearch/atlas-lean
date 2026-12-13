/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.Ext.IntegralDefects.Criteria
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.Tactic

noncomputable section
open CategoryTheory CategoryTheory.Abelian AddCommGrpCat AddCommGrpCat.IntegralDefects
open scoped AddSubgroup
namespace IntegralDefectTests
universe w
variable [HasExt.{w} AddCommGrpCat.{0}]
local notation "D" => AddCircle (1 : ℚ)

-- There is no converse to part (b) without the zero integral dual assumption.
private theorem freeExt : Subsingleton (Ext.{w} (of ℤ) (of ℤ) 1) := by
  let _ : Projective (of ℤ) := by
    change Projective ((forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (ModuleCat.of ℤ ℤ))
    infer_instance
  exact Ext.subsingleton_of_projective ..
example : IsAddTorsionFree (Ext.{w} (of ℤ) (of ℤ) 1) := by let _ := freeExt.{w}; infer_instance
example : ¬ Nonempty (DivisibleBy ℤ ℤ) := by
  rintro ⟨h⟩; obtain ⟨b, hb⟩ := DivisibleBy.surjective_smul ℤ ℤ (show (2:ℤ) ≠ 0 by decide) 1
  change (2:ℤ) * b = 1 at hb; omega
example : ¬ Subsingleton (ℤ →+ ℤ) := fun h => one_ne_zero (DFunLike.congr_fun
  (h.elim (AddMonoidHom.id ℤ) 0) 1)

-- The two properties need not coincide: the rational circle is divisible but contains 2-torsion.
example : IsAddTorsionFree (Ext.{w} (of D) (of ℤ) 1) := torsionFree_ext D ⟨inferInstance⟩
example : ¬ Nonempty (DivisibleBy (Ext.{w} (of D) (of ℤ) 1) ℤ) := by
  intro h; let _ := (divisible_ext_iff.{w} D).mp h
  let t := residueEquiv 2 (by decide) (1 : ZMod 2)
  have ht : t.val = 0 := (nsmul_eq_zero_iff_right (by decide : 2 ≠ 0)).mp
    (AddSubgroup.torsionBy.nsmul_iff.mp t.property)
  exact one_ne_zero ((residueEquiv 2 (by decide)).map_eq_zero_iff.mp (Subtype.ext ht))
example : Nonempty (DivisibleBy (Ext.{w} (of ℚ) (of ℤ) 1) ℤ) :=
  (divisible_ext_iff ℚ).mpr inferInstance
example : IsAddTorsionFree (Ext.{w} (of ℚ) (of ℤ) 1) := torsionFree_ext ℚ ⟨inferInstance⟩

-- Two different defect maps, tested on a nontrivial cyclic source.
private def fifth : ZMod 5 →+ D :=
  (AddSubgroup.torsionBy D 5).subtype.comp (residueEquiv 5 (by decide)).toAddMonoidHom
private def three : (ZMod 5)[5] := ⟨3, AddSubgroup.torsionBy.nsmul_iff.mpr (by decide)⟩
example : quotientEquiv.{w} 5 (ZMod 5) (by decide) (QuotientAddGroup.mk
    (boundary rational_exact (ZMod 5) fifth)) three = 3 := by
  apply (residueEquiv 5 (by decide)).injective; apply Subtype.ext
  exact quotientEquiv_boundary 5 (ZMod 5) (by decide) fifth three
example : ¬ ∃ e : Ext.{w} (of (ZMod 5)) (of ℤ) 1, 5 • e = boundary rational_exact _ fifth := by
  rintro ⟨e, he⟩
  have hz : (QuotientAddGroup.mk (boundary rational_exact (ZMod 5) fifth) :
      _ ⧸ (nsmulAddMonoidHom (α := Ext.{w} (of (ZMod 5)) (of ℤ) 1) 5).range) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨e, he⟩
  have v := quotientEquiv_boundary.{w} 5 (ZMod 5) (by decide) fifth three
  rw [hz, map_zero] at v
  have eq : residueEquiv 5 (by decide) 0 = residueEquiv 5 (by decide) 3 := Subtype.ext v
  exact (by decide : (0:ZMod 5) ≠ 3) ((residueEquiv 5 (by decide)).injective eq)
omit [HasExt.{w} AddCommGrpCat.{0}] in
private lemma cyclic_no_lift (f : ZMod 5 →+ ℤ) : f = 0 := by
  ext a; have h := f.map_nsmul 5 a
  rw [ZModModule.char_nsmul_eq_zero, map_zero, nsmul_eq_mul] at h
  change f a = 0; omega
private def cyclicClass := boundary.{w} (intModSequence_exact 5 (by decide)) (ZMod 5)
  (AddMonoidHom.id _)
example : cyclicClass.{w} ≠ 0 := by
  intro h; obtain ⟨f, hf⟩ := (boundary_zero _ _).mp h
  rw [cyclic_no_lift f, AddMonoidHom.comp_zero] at hf
  exact (by decide : (0 : ZMod 5) ≠ 1) (DFunLike.congr_fun hf 1)
example : 5 • cyclicClass.{w} = 0 := by
  let t := (torsionEquiv.{w} 5 (ZMod 5) (by decide)).symm (QuotientAddGroup.mk (AddMonoidHom.id _))
  have h : t.val = cyclicClass.{w} := torsionEquiv_inverse 5 (ZMod 5) (by decide) _
  exact h ▸ AddSubgroup.torsionBy.nsmul_iff.mp t.property
example : ((residueEquiv 6 (by decide) (5 : ZMod 6)).val : D) = ↑(5 / 6 : ℚ) := by
  exact residueEquiv_cast 6 (by decide) (5:ℤ)

variable (A : Type) [AddCommGroup A] (p : ℕ) [Fact p.Prime]
example : Nonempty ((Ext.{w} (of A) (of ℤ) 1 ⧸
    (nsmulAddMonoidHom (α := Ext.{w} (of A) (of ℤ) 1) p).range) ≃+
    (A[p] →+ ZMod p)) := ⟨quotientEquiv p A (Fact.out : p.Prime).pos⟩
example : Nonempty (AddSubgroup.torsionBy (Ext.{w} (of A) (of ℤ) 1) p ≃+
    (A →+ ZMod p) ⧸ (reduction p A).range) := ⟨torsionEquiv p A (Fact.out : p.Prime).pos⟩
example (h : Subsingleton (A →+ ℤ)) : IsAddTorsionFree (Ext.{w} (of A) (of ℤ) 1) ↔
    Nonempty (DivisibleBy A ℤ) := torsionFree_ext_iff A h

end IntegralDefectTests
