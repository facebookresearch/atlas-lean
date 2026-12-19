/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.DiskFamilyGroups
public import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic

/-! # The two integral attaching degrees and their subfamilies -/

public noncomputable section
open Set Function
namespace TwoThreeDisks

inductive Selection where
  | neither | two | three | both
  deriving DecidableEq
namespace Selection

@[expose]
def keep : Selection → Bool → Bool
  | neither, _ => false
  | two, i => !i
  | three, i => i
  | both, _ => true

@[expose]
def complement : Selection → Selection
  | neither => both | two => three | three => two | both => neither

lemma complement_keep (t : Selection) (i : Bool) : t.complement.keep i = !(t.keep i) := by
  cases t <;> cases i <;> rfl

abbrev Slot (t : Selection) := {i : Bool // t.keep i = true}

@[expose]
def order : Selection → ℕ
  | neither => 0 | two => 2 | three => 3 | both => 1

@[expose]
def degree (b : Bool) : ℤ := if b then 3 else 2

variable (t : Selection)

def weight : (t.Slot →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun j ↦ AddMonoidHom.mulLeft (degree j.val)

@[simp] lemma weight_single (i : t.Slot) (k : ℤ) :
    t.weight (Finsupp.single i k) = degree i.val * k :=
  Finsupp.liftAddHom_apply_single _ i k

@[expose]
def coeff (x : t.Slot →₀ ℤ) (b : Bool) : ℤ := if h : t.keep b then x ⟨b, h⟩ else 0

@[simp] lemma coeff_zero (b : Bool) : t.coeff 0 b = 0 := by
  unfold coeff; split_ifs <;> rfl

lemma coeff_ext {x y : t.Slot →₀ ℤ} (h₀ : t.coeff x false = t.coeff y false)
    (h₁ : t.coeff x true = t.coeff y true) : x = y := by
  ext ⟨i, hi⟩; cases i
  · simpa [coeff, hi] using h₀
  · simpa [coeff, hi] using h₁

private def readCoeff (b : Bool) : (t.Slot →₀ ℤ) →+ ℤ where
  toFun x := t.coeff x b
  map_zero' := by simp [coeff]
  map_add' x y := by unfold coeff; split <;> simp

lemma weight_apply (x : t.Slot →₀ ℤ) : t.weight x = 2 * t.coeff x false + 3 * t.coeff x true := by
  classical
  let v := (AddMonoidHom.mulLeft (2 : ℤ)).comp (t.readCoeff false) +
    (AddMonoidHom.mulLeft (3 : ℤ)).comp (t.readCoeff true)
  have h : t.weight = v := by
    apply Finsupp.addHom_ext; rintro ⟨i, hi⟩ k
    rw [weight_single]; change degree i * k = _
    cases i <;> simp [v, degree, coeff, readCoeff, hi, Subtype.ext_iff]
  exact DFunLike.congr_fun h x

@[expose]
def vector (a b : ℤ) : t.Slot →₀ ℤ := Finsupp.equivFunOnFinite.symm fun i ↦ if i.val then b else a

lemma coeff_vector (a b : ℤ) (i : Bool) : t.coeff (t.vector a b) i =
    if t.keep i then (if i then b else a) else 0 := by simp [coeff, vector]; split <;> rfl

lemma degree_range : t.weight.range = AddSubgroup.zmultiples (t.order : ℤ) := by
  ext k; rw [Int.mem_zmultiples_iff]; constructor
  · rintro ⟨x, rfl⟩; rw [weight_apply]; cases t <;> simp [coeff, keep, order]
  · rintro ⟨z, rfl⟩; cases t
    · exact ⟨0, by simp [order]⟩
    · exact ⟨two.vector z 0, by rw [weight_apply, coeff_vector, coeff_vector]; simp [keep, order]⟩
    · exact ⟨three.vector 0 z, by rw [weight_apply, coeff_vector, coeff_vector]; simp [keep, order]⟩
    · exact ⟨both.vector (-z) z, by
        rw [weight_apply, coeff_vector, coeff_vector]; simp [keep, order]; ring⟩

lemma proper_kernel (ht : t ≠ both) : Subsingleton t.weight.ker := by
  apply _root_.subsingleton_of_forall_eq 0; rintro ⟨x, h⟩; apply Subtype.ext; change x = 0
  change t.weight x = 0 at h; rw [weight_apply] at h
  apply coeff_ext <;> rw [coeff_zero] <;> cases t <;> simp_all [keep, coeff]

-- Reading the sum of the two coefficients rather than dividing lets both integral
-- coordinates of the inverse be read directly, with no divisibility choices.
def relationZ : both.weight.ker ≃+ ℤ where
  toFun x := both.coeff x.val false + both.coeff x.val true
  invFun n := ⟨both.vector (3 * n) (-2 * n), by
    change both.weight _ = 0
    rw [weight_apply, coeff_vector, coeff_vector]; simp [keep]; ring⟩
  left_inv x := by
    have h := x.prop; change both.weight x.val = 0 at h; rw [weight_apply] at h
    apply Subtype.ext; apply coeff_ext <;> rw [coeff_vector] <;>
      simp only [keep, ite_true, Bool.false_eq_true, ite_false] <;> omega
  right_inv n := by
    change both.coeff (both.vector _ _) false + both.coeff (both.vector _ _) true = n
    rw [coeff_vector, coeff_vector]; simp [keep]; ring
  map_add' x y := by
    let i : both.Slot := ⟨false, rfl⟩; let j : both.Slot := ⟨true, rfl⟩
    change (x.val i + y.val i) + (x.val j + y.val j) = (x.val i + x.val j) + (y.val i + y.val j)
    abel

lemma relation_marked (n : ℤ) : (relationZ.symm n).val = both.vector (3 * n) (-2 * n) := by rfl

end Selection
end TwoThreeDisks
