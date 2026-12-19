/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.ProjectiveProduct.Cycles
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Free integer coordinates and order-two coordinates in every degree
-/

public noncomputable section
open CategoryTheory HomologicalComplex
namespace CellularHomology.ProjectiveProduct
variable {m n : ℕ} (co : Bool) (d : ℤ)
local notation "K" => complex m n ℤ co

lemma class_zero (z : Marks m n co d ℤ ℤ) : cycleClass co d z = 0 ↔
    z.1 = 0 ∧ ∀ a, 2 ∣ z.2 a := by
  rw [cycleClass, moduleCatHomologyClass_eq_zero_iff _ _ _ _
    (show (ComplexShape.down ℤ).prev d = d + 1 by simp)]
  constructor
  · rintro ⟨y, hy⟩
    have eq := read_normal co (j := d) rfl y
    rw [hy, read_rep] at eq
    constructor
    · funext a; have e := congrFun eq (.single a.val.1 a.val.2)
      rw [marked_free, extend_read, dite_eq_left a.property] at e; exact e
    · intro a; refine ⟨(basis co (d + 1) y).val (src co a.val), ?_⟩
      have e := congrFun eq (dst co a.val)
      rw [marked_dst, normal_dst, extend_read, dite_eq_left a.property] at e
      simpa [nsmul_eq_mul] using e
  · rintro ⟨hf, ht⟩; let w : Target m n co d → ℤ := fun a => (ht a).choose
    let v := preimage co d w
    refine ⟨(basis co (d + 1)).symm v, (basis co d).injective ?_⟩
    rw [read_rep]; apply Subtype.ext; rw [read_normal co rfl, AddEquiv.apply_symm_apply]
    funext p; refine by_positions co (P := fun p => _ = _) ?_ ?_ ?_ p
    · intro i j; rw [marked_free, hf]; simp [normal]
    · intro a; rw [normal_dst, marked_dst, preimage_src]
      by_cases h : grade co (dst co a) = d
      · rw [extend_read, extend_read, dite_eq_left h, dite_eq_left h]
        simpa [nsmul_eq_mul, w] using ((ht ⟨a,h⟩).choose_spec).symm
      · rw [extend_read, extend_read, dite_eq_right h, dite_eq_right h, nsmul_zero]
    · intro a; rw [normal_src, marked_src]

private def residues : Marks m n co d ℤ ℤ →+ Marks m n co d ℤ (ZMod 2) where
  toFun z := (z.1, fun a => (z.2 a : ZMod 2))
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

private lemma residues_onto : Function.Surjective (residues (m := m) (n := n) co d) := by
  intro z; exact ⟨(z.1, fun a => (ZMod.intCast_surjective (z.2 a)).choose),
    Prod.ext rfl (funext fun a => (ZMod.intCast_surjective (z.2 a)).choose_spec)⟩

private lemma kernels : (cycleClass (m := m) (n := n) co d).toAddMonoidHom.ker =
    (residues co d).ker := by
  ext z; change cycleClass co d z = 0 ↔ residues co d z = 0; rw [class_zero]
  constructor
  · rintro ⟨h,t⟩; exact Prod.ext h <| funext fun a =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (t a)
  · intro e; exact ⟨congrArg Prod.fst e, fun a => (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      (congrFun (congrArg Prod.snd e) a)⟩

/-- **Integral cellular homology and cohomology of a product of two real projective spaces.**
In each degree of the finite $\mathbb{RP}^m\times\mathbb{RP}^n$ grid, there is one free integer
coordinate per singleton product in that degree. Each strip contributes one order-two coordinate
at its lower end in homology, or its upper end in cohomology. A square with bottom degree $s$
contributes order-two coordinates in homological degrees $s,s+1$ and cohomological degrees
$s+1,s+2$. The descending complex for cochains is indexed by minus the cohomological degree.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 1, printed p. 280, for the cellular groups. The block coordinates are
derived here. -/
def integral : (K).homology d ≃+ Marks m n co d ℤ (ZMod 2) :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (classes_onto m n co d)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (kernels co d)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (residues_onto co d)))

lemma integral_read (z : Marks m n co d ℤ ℤ) : integral co d (cycleClass co d z) =
    (z.1, fun a => (z.2 a : ZMod 2)) := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective
    (cycleClass (m := m) (n := n) co d).toAddMonoidHom (classes_onto m n co d)
  let f := (QuotientAddGroup.quotientAddEquivOfEq (kernels (m := m) (n := n) co d)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (residues_onto co d))
  change f (e.symm (e (QuotientAddGroup.mk z))) = _; rw [e.symm_apply_apply]; rfl

end CellularHomology.ProjectiveProduct
