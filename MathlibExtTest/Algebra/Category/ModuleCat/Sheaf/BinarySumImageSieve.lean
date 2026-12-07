/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.BinarySumImageSieve
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Topology.Sheaves.SheafOfFunctions

/-! On a proper open of the discrete two-point space, the section `10` is a sum of values
`4` and `6`, neither of which can account for it alone. The section `1` is excluded on that open. -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped CategoryTheory.InternalSheafAlgebra

namespace BinarySumImageSieveTest

private abbrev space : TopCat := @TopCat.of Bool ⊥
private abbrev site := Opens.grothendieckTopology space
private abbrev whole : Opens space := ⊤
private def left : Opens space := ⟨{true}, by trivial⟩
private def intoWhole : left ⟶ whole := homOfLE le_top
private def leftPoint : left := ⟨true, rfl⟩

example : left ≠ whole := by
  intro h
  have hp : (false : space) ∈ whole := Set.mem_univ false
  rw [← h] at hp
  exact Bool.false_ne_true hp

private def rings : space.Sheaf CommRingCat.{0} where
  obj :=
    { obj := fun U ↦ CommRingCat.of (U.unop → ℤ)
      map := fun {U V} i ↦ CommRingCat.ofHom (RingHom.pi fun p : V.unop ↦
        Pi.evalRingHom (fun _ : U.unop ↦ ℤ) ⟨p.1, i.unop.le p.2⟩)
      map_id := by intro U; ext s p; rfl
      map_comp := by intro U V W i j; ext s p; rfl }
  property := (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget CommRingCat)).mpr
    (TopCat.Presheaf.toType_isSheaf space ℤ)

attribute [local instance] CommRingObj.ofSheaf

private abbrev R := ModuleObj.underlyingRingSheaf site rings
private abbrev S := SheafOfModules.unit R
private abbrev F := PresheafOfModules.toPresheaf R.obj
private abbrev twice : S ⟶ S := 𝟙 S + 𝟙 S
private abbrev f : S ⟶ S := twice + twice
private abbrev g : S ⟶ S := f + twice
private abbrev sumMap : S ⊞ S ⟶ S := biprod.desc f g

private def constant (W : Opens space) (n : ℤ) : S.val.obj (op W) := fun _ ↦ n

private theorem f_value (W : Opens space) (x : S.val.obj (op W)) (p : W) :
    f.val.app (op W) x p = 4 * x p := by
  change (x p + x p) + (x p + x p) = 4 * x p
  omega

private theorem g_value (W : Opens space) (x : S.val.obj (op W)) (p : W) :
    g.val.app (op W) x p = 6 * x p := by
  change ((x p + x p) + (x p + x p)) + (x p + x p) = 6 * x p
  omega

private def leftWitness : (S ⊞ S).val.obj (op left) :=
    (biprod.inl : S ⟶ S ⊞ S).val.app (op left) (constant left 1) +
      (biprod.inr : S ⟶ S ⊞ S).val.app (op left) (constant left 1)

private theorem leftWitness_image : sumMap.val.app (op left) leftWitness =
    S.val.map intoWhole.op (constant whole 10) := by
  have h₁ := congrArg (fun k : S ⟶ S ↦ k.val.app (op left) (constant left 1))
    (biprod.inl_desc f g)
  have h₂ := congrArg (fun k : S ⟶ S ↦ k.val.app (op left) (constant left 1))
    (biprod.inr_desc f g)
  change sumMap.val.app (op left) ((biprod.inl : S ⟶ S ⊞ S).val.app (op left)
    (constant left 1)) = f.val.app (op left) (constant left 1) at h₁
  change sumMap.val.app (op left) ((biprod.inr : S ⟶ S ⊞ S).val.app (op left)
    (constant left 1)) = g.val.app (op left) (constant left 1) at h₂
  unfold leftWitness
  rw [map_add, h₁, h₂]
  funext p
  change f.val.app (op left) (constant left 1) p +
    g.val.app (op left) (constant left 1) p = 10
  rw [f_value, g_value]
  rfl

example : Presheaf.imageSieve (F.map sumMap.val) (U := whole) (constant whole 10) intoWhole :=
  ⟨leftWitness, leftWitness_image⟩

private theorem leftWitness_native_projections :
    (biprod.fst : S ⊞ S ⟶ S).val.app (op left) leftWitness = constant left 1 ∧
      (biprod.snd : S ⊞ S ⟶ S).val.app (op left) leftWitness = constant left 1 := by
  let x := constant left 1
  let ev : (S ⟶ S) → S.val.obj (op left) := fun k ↦ k.val.app (op left) x
  have h11 := congrArg ev (biprod.inl_fst (X := S) (Y := S))
  have h12 := congrArg ev (biprod.inr_fst (X := S) (Y := S))
  have h21 := congrArg ev (biprod.inl_snd (X := S) (Y := S))
  have h22 := congrArg ev (biprod.inr_snd (X := S) (Y := S))
  unfold leftWitness
  constructor
  · rw [map_add]
    exact (congrArg₂ (· + ·) h11 h12).trans (add_zero x)
  · rw [map_add]
    exact (congrArg₂ (· + ·) h21 h22).trans (zero_add x)

example : f.val.app (op left)
      ((biprod.fst : S ⊞ S ⟶ S).val.app (op left) leftWitness) leftPoint = 4 ∧
    g.val.app (op left)
      ((biprod.snd : S ⊞ S ⟶ S).val.app (op left) leftWitness) leftPoint = 6 := by
  rw [leftWitness_native_projections.1, leftWitness_native_projections.2, f_value, g_value]
  decide

example : (biprod.fst : S ⊞ S ⟶ S).val.app (op left) leftWitness = constant left 1 ∧
    (biprod.snd : S ⊞ S ⟶ S).val.app (op left) leftWitness = constant left 1 :=
  ModuleObj.biprodCoprojections_sections site rings left (constant left 1) (constant left 1)

example : (¬ ∃ x, f.val.app (op left) x = S.val.map intoWhole.op (constant whole 10)) ∧
    (¬ ∃ y, g.val.app (op left) y = S.val.map intoWhole.op (constant whole 10)) := by
  constructor
  · rintro ⟨x, hx⟩
    have h := congrArg (fun a : S.val.obj (op left) ↦ a leftPoint) hx
    rw [f_value] at h
    change 4 * x leftPoint = 10 at h
    omega
  · rintro ⟨y, hy⟩
    have h := congrArg (fun a : S.val.obj (op left) ↦ a leftPoint) hy
    rw [g_value] at h
    change 6 * y leftPoint = 10 at h
    omega

example : ¬ Presheaf.imageSieve (F.map sumMap.val) (U := whole) (constant whole 1) intoWhole := by
  rintro ⟨z, hz⟩
  have h := congrArg (fun k : S ⊞ S ⟶ S ↦ k.val.app (op left) z leftPoint)
    (biprod.desc_eq (f := f) (g := g))
  change sumMap.val.app (op left) z leftPoint =
    f.val.app (op left) ((biprod.fst : S ⊞ S ⟶ S).val.app (op left) z) leftPoint +
    g.val.app (op left) ((biprod.snd : S ⊞ S ⟶ S).val.app (op left) z) leftPoint at h
  have hval := congrArg (fun a : S.val.obj (op left) ↦ a leftPoint) hz
  change sumMap.val.app (op left) z leftPoint = 1 at hval
  rw [h, f_value, g_value] at hval
  omega

private theorem ten_image : ∃! t : (image sumMap).val.obj (op whole),
    (image.ι sumMap).val.app (op whole) t = constant whole 10 := by
  apply (ModuleObj.existsUnique_biprodDesc_imageSection_iff site rings f g whole
    (constant whole 10)).2
  refine ⟨⊤, site.top_mem _, ?_⟩
  intro V i _
  refine ⟨constant V 1, constant V 1, ?_⟩
  funext p
  change f.val.app (op V) (constant V 1) p + g.val.app (op V) (constant V 1) p = 10
  rw [f_value, g_value]
  rfl

end BinarySumImageSieveTest
