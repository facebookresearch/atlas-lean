/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.CircularRearrangementCuts
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Basic.Complex.Basic

/-!
# Distinct inversion and transposition actions on a circular genome

Work in progress.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.CircularRearrangementActions

open Equiv (Perm)
open Finset Domains.Biology.ComputationalBiology.CircularRearrangementCuts

variable {n : ℕ}

/-! ### Orientations of the regions and arcs between junctions -/

lemma bar_eq_nextPos_bar_iff (x y : SignedPos n) :
    bar n x = nextPos n (bar n y) ↔ nextPos n x = y := by
  rcases x with ⟨p, _ | _⟩ <;> rcases y with ⟨q, _ | _⟩ <;>
    simp [eq_sub_iff_add_eq, sub_eq_iff_eq_add]

-- The flip `i ↦ c - i` of the junctions.
def junctionRefl (c : ZMod n) : Perm (ZMod n) where
  toFun i := c - i
  invFun i := c - i
  left_inv i := by simp
  right_inv i := by simp

@[simp] lemma junctionRefl_apply (c i : ZMod n) : junctionRefl c i = c - i := rfl

-- Whether `α` sends position `p` to an inverted position.
def signAt (α : Perm (SignedPos n)) (p : ZMod n) : Bool := (α (p, false)).2

lemma signAt_mul_rot (α : Perm (SignedPos n)) (s p : ZMod n) :
    signAt (α * rot s) p = signAt α (p + s) := rfl

lemma signAt_mul_refl {α : Perm (SignedPos n)} (hα : α ∈ hyperoctahedral n) (j p : ZMod n) :
    signAt (α * CircularRearrangementCuts.refl j) p = !signAt α (-j - p) := by
  have := mem_hyperoctahedral.1 hα (-j - p, false)
  simp only [bar_apply, Bool.not_false] at this
  simp only [signAt, Perm.mul_apply, CircularRearrangementCuts.refl_apply, Bool.not_false, this]

lemma signAt_dihedral_mul {d α : hyperoctahedral n} (hd : d ∈ dihedral n) :
    ∃ b : Bool, ∀ p, signAt (d * α).1 p = xor b (signAt α.1 p) := by
  obtain ⟨g, rfl⟩ := hd
  cases g with
  | r s => exact ⟨false, fun p => by simp [signAt]⟩
  | sr j => exact ⟨true, fun p => by simp [signAt]⟩

-- For each ordered pair `(i, j)` of distinct junctions of `S`, the length `(j - i).val` of the
-- arc from position `i + 1` to position `j`, with whether its two end positions have
-- different orientations under `σ`.
noncomputable def pairData (S : Finset (ZMod n)) (σ : ZMod n → Bool) : Multiset (ℕ × Bool) :=
  ∑ i ∈ S, ∑ j ∈ S, if i = j then 0 else {((j - i).val, xor (σ (i + 1)) (σ j))}

lemma pairData_xor (S : Finset (ZMod n)) (σ : ZMod n → Bool) (b : Bool) :
    pairData S (fun p => xor b (σ p)) = pairData S σ := by
  unfold pairData
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases b <;> simp

lemma pairData_map_subRight (S : Finset (ZMod n)) (σ : ZMod n → Bool) (s : ZMod n) :
    pairData (S.map (Equiv.subRight s).toEmbedding) (fun p => σ (p + s)) = pairData S σ := by
  unfold pairData
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.subRight_apply, sub_left_inj, sub_sub_sub_cancel_right,
    sub_add_cancel]
  rw [show i - s + 1 + s = i + 1 by ring]

lemma pairData_map_junctionRefl (S : Finset (ZMod n)) (σ : ZMod n → Bool) (c : ZMod n) :
    pairData (S.map (junctionRefl c).toEmbedding) (fun p => !σ (c + 1 - p)) = pairData S σ := by
  unfold pairData
  simp_rw [Finset.sum_map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.coe_toEmbedding, junctionRefl_apply, sub_right_inj, sub_sub_sub_cancel_left]
  by_cases hij : i = j
  · simp [hij]
  · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij,
      show c + 1 - (c - j + 1) = j by ring, show c + 1 - (c - i) = i + 1 by ring]
    cases σ j <;> cases σ (i + 1) <;> rfl

variable [NeZero n]

/-! ### Right multiplication by the dihedral group moves the cut set -/

lemma mem_cuts_mul_refl {α : Perm (SignedPos n)} (hα : α ∈ hyperoctahedral n) (j i : ZMod n) :
    i ∈ cuts (α * CircularRearrangementCuts.refl j) ↔ -j - 1 - i ∈ cuts α := by
  have hb : ∀ x, α (bar n x) = bar n (α x) := mem_hyperoctahedral.1 hα
  rw [mem_cuts, mem_cuts, not_iff_not]
  have e1 : CircularRearrangementCuts.refl j (nextPos n (i, false)) =
      bar n (-j - 1 - i, false) := by
    show ((-j - (i + 1), !false) : SignedPos n) = (-j - 1 - i, !false)
    congr 1; ring
  have e2 : CircularRearrangementCuts.refl j (i, false) =
      bar n (nextPos n (-j - 1 - i, false)) := by
    show ((-j - i, !false) : SignedPos n) = (-j - 1 - i + 1, !false)
    congr 1; ring
  rw [Perm.mul_apply, Perm.mul_apply, e1, e2, hb, hb, bar_eq_nextPos_bar_iff]
  exact eq_comm

lemma cuts_mul_refl {α : Perm (SignedPos n)} (hα : α ∈ hyperoctahedral n) (j : ZMod n) :
    cuts (α * CircularRearrangementCuts.refl j) =
      (cuts α).map (junctionRefl (-j - 1)).toEmbedding := by
  ext i
  rw [mem_cuts_mul_refl hα, Finset.mem_map_equiv]
  rfl

lemma cuts_mul_rot (α : Perm (SignedPos n)) (s : ZMod n) :
    cuts (α * rot s) = (cuts α).map (Equiv.subRight s).toEmbedding := by
  ext i
  rw [mem_cuts_mul_rot, Finset.mem_map_equiv]
  rfl

-- Cut sets of `d₁ α d₂` are images of that of `α` under a rotation or a flip of the junctions.
theorem cuts_mul_mul {d₁ α d₂ : hyperoctahedral n} (hd₁ : d₁ ∈ dihedral n)
    (hd₂ : d₂ ∈ dihedral n) :
    ∃ c : ZMod n, cuts (d₁ * α * d₂).1 = (cuts α.1).image (· + c) ∨
      cuts (d₁ * α * d₂).1 = (cuts α.1).image (c - ·) := by
  rw [mul_assoc, cuts_dihedral_mul hd₁]
  obtain ⟨g, rfl⟩ := hd₂
  cases g with
  | r s =>
    refine ⟨-s, Or.inl ?_⟩
    change cuts (α.1 * rot s) = _
    rw [cuts_mul_rot, Finset.map_eq_image]
    congr 1
    funext x
    exact sub_eq_add_neg x s
  | sr j =>
    refine ⟨-j - 1, Or.inr ?_⟩
    change cuts (α.1 * CircularRearrangementCuts.refl j) = _
    rw [cuts_mul_refl α.2, Finset.map_eq_image]
    rfl

lemma card_cuts_mul_mul {d₁ α d₂ : hyperoctahedral n} (hd₁ : d₁ ∈ dihedral n)
    (hd₂ : d₂ ∈ dihedral n) : (cuts (d₁ * α * d₂).1).card = (cuts α.1).card := by
  obtain ⟨c, h | h⟩ := cuts_mul_mul (α := α) hd₁ hd₂ <;> rw [h]
  · exact Finset.card_image_of_injective _ (add_left_injective c)
  · exact Finset.card_image_of_injective _ (sub_right_injective (b := c))

/-! ### An invariant of the double coset -/

-- The arcs between cuts of `α`, with their relative orientation.
noncomputable def actionData (α : Perm (SignedPos n)) : Multiset (ℕ × Bool) :=
  pairData (cuts α) (signAt α)

lemma actionData_dihedral_mul {d α : hyperoctahedral n} (hd : d ∈ dihedral n) :
    actionData (d * α).1 = actionData α.1 := by
  obtain ⟨b, hb⟩ := signAt_dihedral_mul (α := α) hd
  unfold actionData
  rw [cuts_dihedral_mul hd, funext hb, pairData_xor]

lemma actionData_mul_rot (α : Perm (SignedPos n)) (s : ZMod n) :
    actionData (α * rot s) = actionData α := by
  unfold actionData
  rw [cuts_mul_rot, show signAt (α * rot s) = fun p => signAt α (p + s) from
    funext fun p => signAt_mul_rot α s p]
  exact pairData_map_subRight _ _ s

lemma actionData_mul_refl {α : Perm (SignedPos n)} (hα : α ∈ hyperoctahedral n) (j : ZMod n) :
    actionData (α * CircularRearrangementCuts.refl j) = actionData α := by
  unfold actionData
  rw [cuts_mul_refl hα]
  have : signAt (α * CircularRearrangementCuts.refl j) =
      fun p => !signAt α (-j - 1 + 1 - p) := by
    funext p
    rw [signAt_mul_refl hα, show -j - 1 + 1 - p = -j - p by ring]
  rw [this]
  exact pairData_map_junctionRefl _ _ _

theorem actionData_mul_mul {d₁ α d₂ : hyperoctahedral n} (hd₁ : d₁ ∈ dihedral n)
    (hd₂ : d₂ ∈ dihedral n) : actionData (d₁ * α * d₂).1 = actionData α.1 := by
  rw [mul_assoc, actionData_dihedral_mul hd₁]
  obtain ⟨g, rfl⟩ := hd₂
  cases g with
  | r s => exact actionData_mul_rot α.1 s
  | sr j => exact actionData_mul_refl α.2 j

end Domains.Biology.ComputationalBiology.CircularRearrangementActions
