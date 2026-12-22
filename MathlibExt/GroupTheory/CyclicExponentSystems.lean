/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupKnapsack
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Linearizing exponent equations specified over one element

When the constants and powered bases are given as integer powers of the same element `g`,
an ordered word evaluates to `g` raised to an integer affine form in the natural-number
assignment. An equation to the identity becomes divisibility by `orderOf g`. In the
infinite-order case, that condition becomes an ordinary integer equation. Only the supplied
powers are used; the ambient group need not be commutative.
-/

@[expose] public section

namespace GroupKnapsack

/-- A constant exponent or a coefficient on a named natural-number variable. -/
inductive CyclicExponentFactor (ι : Type*) where
  /-- The constant factor `g ^ c`. -/
  | const (c : ℤ)
  /-- The factor `(g ^ c) ^ x i`. -/
  | power (c : ℤ) (i : ι)

variable {G ι : Type*}

/-- The integer contribution of a factor under the assignment. -/
def CyclicExponentFactor.evalExponent (x : ι → ℕ) : CyclicExponentFactor ι → ℤ
  | .const c => c
  | .power c i => c * (x i : ℤ)

/-- The sum of the integer contributions in a word. -/
def cyclicExponentSum (x : ι → ℕ) (w : List (CyclicExponentFactor ι)) : ℤ :=
  (w.map (CyclicExponentFactor.evalExponent x)).sum

variable [Group G]

/-- Instantiate a factor by taking the specified integer power of `g`. -/
def CyclicExponentFactor.instantiate (g : G) : CyclicExponentFactor ι → ExponentFactor G ι
  | .const c => .const (g ^ c)
  | .power c i => .pow (g ^ c) i

/-- Instantiate every word at the same element, retaining factor order and variable names. -/
def cyclicExponentSystem (g : G) (es : List (List (CyclicExponentFactor ι))) :
    List (List (ExponentFactor G ι)) :=
  es.map (List.map (CyclicExponentFactor.instantiate g))

/-- A factor evaluates to the common element raised to its integer contribution. -/
theorem CyclicExponentFactor.eval_instantiate (g : G) (x : ι → ℕ)
    (factor : CyclicExponentFactor ι) :
    (factor.instantiate g).eval x = g ^ factor.evalExponent x := by
  cases factor with
  | const c => rfl
  | power c i =>
    change (g ^ c) ^ x i = g ^ (c * (x i : ℤ))
    rw [zpow_mul, zpow_natCast]

/-- The ordered product is the common element raised to the sum of factor contributions. -/
theorem eval_cyclic_word (g : G) (x : ι → ℕ) (w : List (CyclicExponentFactor ι)) :
    ((w.map (CyclicExponentFactor.instantiate g)).map (ExponentFactor.eval x)).prod =
      g ^ cyclicExponentSum x w := by
  induction w with
  | nil => simp [cyclicExponentSum]
  | cons factor w ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, factor.eval_instantiate, ih]
    simp only [cyclicExponentSum, List.map_cons, List.sum_cons, zpow_add]

/-- An instantiated word is the identity exactly when the order divides the exponent sum. -/
theorem cyclic_word_eq_one_iff (g : G) (x : ι → ℕ) (w : List (CyclicExponentFactor ι)) :
    ((w.map (CyclicExponentFactor.instantiate g)).map (ExponentFactor.eval x)).prod = 1 ↔
      (orderOf g : ℤ) ∣ cyclicExponentSum x w := by
  rw [eval_cyclic_word]
  exact orderOf_dvd_iff_zpow_eq_one.symm

/-- A single assignment solves the instantiated system exactly when it solves all of the
affine divisibility constraints. Natural-number assignments are kept unchanged. -/
theorem exponentSystemSolvable_cyclic_iff (g : G) (es : List (List (CyclicExponentFactor ι))) :
    ExponentSystemSolvable (cyclicExponentSystem g es) ↔ ∃ x : ι → ℕ,
      ∀ w ∈ es, (orderOf g : ℤ) ∣ cyclicExponentSum x w := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, fun w hw => (cyclic_word_eq_one_iff g x w).mp (hx _ (List.mem_map_of_mem hw))⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact (cyclic_word_eq_one_iff g x v).mpr (hx v hv)

/-- For an infinite-order element, the affine forms must vanish exactly. -/
theorem exponentSystemSolvable_cyclic_iff_of_orderOf_eq_zero (g : G)
    (es : List (List (CyclicExponentFactor ι))) (infinite : orderOf g = 0) :
    ExponentSystemSolvable (cyclicExponentSystem g es) ↔ ∃ x : ι → ℕ,
      ∀ w ∈ es, cyclicExponentSum x w = 0 := by
  rw [exponentSystemSolvable_cyclic_iff, infinite]
  simp only [Nat.cast_zero, zero_dvd_iff]

end GroupKnapsack
