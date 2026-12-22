/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Constructions.AffineLineSpace.Mobius
import Mathlib.Tactic

/-!
# Deleting the rim of the compact square model
-/

public noncomputable section
open Set Function
namespace Topology.AffineLineSpace
local notation "J" => Icc (-1 : ℝ) 1
local notation "K" => Ioo (-1 : ℝ) 1
local notation "Lines" => {A : AffineSubspace ℝ ℂ //
  Module.finrank ℝ (AffineSubspace.direction A) = 1}
attribute [local instance] lineTopology
local notation "closedRel" => (fun p q : J × J => Subtype.val (Prod.fst p) = -1 ∧
  Subtype.val (Prod.fst q) = 1 ∧ Subtype.val (Prod.snd q) = -Subtype.val (Prod.snd p))
private abbrev openRel (p q : J × K) := p.1.val = -1 ∧ q.1.val = 1 ∧ q.2.val = -p.2.val

@[expose]
def magnitude : Quot closedRel → ℝ := Quot.lift (fun p : J × J => |p.2.val|)
  (fun _ _ h => by rw [h.2.2, abs_neg])
private lemma mag_cont : Continuous magnitude := continuous_quot_lift _
  ((continuous_subtype_val.comp continuous_snd).abs)
local notation "U" => magnitude ⁻¹' Iio (1 : ℝ)

private def inner (p : J × K) : U := ⟨Quot.mk _ (p.1, inclusion Ioo_subset_Icc_self p.2),
  abs_lt.mpr p.2.property⟩
private lemma inner_quot : IsQuotientMap inner := by
  let Q := Quot.mk closedRel
  let e : J × K ≃ₜ (Q ⁻¹' U) := {
    toFun p := ⟨(p.1, inclusion Ioo_subset_Icc_self p.2), abs_lt.mpr p.2.property⟩
    invFun p := (p.val.1, ⟨p.val.2.val, abs_lt.mp p.property⟩)
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := (continuous_fst.prodMk
      ((continuous_inclusion Ioo_subset_Icc_self).comp continuous_snd)).subtype_mk _
    continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _) }
  exact (isQuotientMap_quot_mk.restrictPreimage_isOpen
    (isOpen_Iio.preimage mag_cont)).comp e.isQuotientMap

private lemma closed_sound (p q : J × J) (h : closedRel p q) :
    normalLine (arc p.1, p.2.val) = normalLine (arc q.1, q.2.val) := by
  apply (same_line ..).mpr; right; refine ⟨?_, h.2.2⟩
  apply Subtype.ext; rw [Circle.coe_neg]; apply Complex.ext <;> simp [arc, h.1, h.2.1]

private lemma inner_fibers {p q : J × K} (h : inner p = inner q) :
    Quot.mk openRel p = Quot.mk openRel q := by
  let f := Quot.lift (fun z : J × J => normalLine (arc z.1, z.2.val)) closed_sound
  have H := congrArg (fun z : U => f z.val) h
  rcases strip_fiber (p := (p.1, p.2.val)) (q := (q.1, q.2.val)) H with same | k | k
  · exact congrArg (Quot.mk openRel)
      (Prod.ext (Prod.mk.inj same).1 (Subtype.ext (Prod.mk.inj same).2))
  · exact Quot.sound k
  · exact (Quot.sound (r := openRel) k).symm

/-- **Deleting the horizontal edges after Möbius gluing gives the space of affine plane lines.**
In the quotient of the closed square $[-1,1]^2$ identifying $(-1,t)$ with $(1,-t)$, delete the
classes of the horizontal edges $|t|=1$. The resulting open subspace is homeomorphic to the
space of real affine lines in the plane.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§23, Problem 23.1(b), printed p. 128. -/
def deletedRim : U ≃ₜ Lines := by
  let q := Quot.lift inner (fun x y (h : openRel x y) => Subtype.ext
    (Quot.sound (r := closedRel) (a := (x.1, inclusion Ioo_subset_Icc_self x.2))
      (b := (y.1, inclusion Ioo_subset_Icc_self y.2)) h))
  have hq : IsQuotientMap q := .of_comp continuous_quot_mk
    (continuous_quot_lift _ inner_quot.continuous) inner_quot
  have hi : Injective q := by rintro ⟨p⟩ ⟨s⟩ h; exact inner_fibers h
  exact ((isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hq, hi⟩).homeomorph _).symm.trans openMobius

end Topology.AffineLineSpace
