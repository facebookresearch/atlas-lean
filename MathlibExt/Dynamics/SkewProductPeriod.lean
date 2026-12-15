/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Least periods in group skew products

For a self-map `f` and an increment `c x` in a group, advance the base by
`f` and multiply the group coordinate on the left by `c x`. Later increments
therefore occur farther to the left in the ordered product. At a base return,
subsequent blocks use the same product. The lifted least period is the base
least period times the order of that product, with the usual zero convention
for a missing positive return or infinite order.
-/

public section

namespace Function

variable {X G : Type*} [Group G]

/-- Advance the base and left-multiply the group coordinate by the current increment. -/
@[expose] def skewProductStep (f : X → X) (c : X → G) (z : X × G) : X × G :=
  (f z.1, c z.1 * z.2)

/-- Ordered increments along the first `n` steps, with newer factors on the left. -/
@[expose] def skewOrbitProduct (f : X → X) (c : X → G) : ℕ → X → G
  | 0, _ => 1
  | n + 1, x => c (f^[n] x) * skewOrbitProduct f c n x

/-- Iterating the skew step accumulates exactly the ordered product. -/
theorem iterate_skewProductStep_apply (f : X → X) (c : X → G) (n : ℕ) (x : X) (a : G) :
    (skewProductStep f c)^[n] (x, a) = (f^[n] x, skewOrbitProduct f c n x * a) := by
  induction n with
  | zero =>
    change (x, a) = (x, 1 * a)
    rw [one_mul]
  | succ n ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply']
    simp only [skewProductStep, skewOrbitProduct, mul_assoc]

/-- At a base return, `m` consecutive blocks act by the `m`th power of the same product. -/
theorem iterate_skewProductStep_mul_of_return (f : X → X) (c : X → G) {p : ℕ} {x : X}
    (returns : IsPeriodicPt f p x) (m : ℕ) (a : G) :
    (skewProductStep f c)^[p * m] (x, a) = (x, (skewOrbitProduct f c p x)^m * a) := by
  have baseStep : f^[p] x = x := returns
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm (p * m) p, iterate_add_apply, ih,
      iterate_skewProductStep_apply, baseStep]
    simp only [pow_succ', mul_assoc]

/-- A multiple of a base return is a lifted return exactly when the corresponding
power of the ordered increment product is the identity. -/
theorem isPeriodicPt_skewProductStep_mul_iff (f : X → X) (c : X → G) {p : ℕ} {x : X}
    (returns : IsPeriodicPt f p x) (m : ℕ) (a : G) :
    IsPeriodicPt (skewProductStep f c) (p * m) (x, a) ↔ (skewOrbitProduct f c p x)^m = 1 := by
  change (skewProductStep f c)^[p * m] (x, a) = (x, a) ↔ _
  rw [iterate_skewProductStep_mul_of_return f c returns]
  constructor
  · intro h
    have eq := congrArg Prod.snd h
    change (skewOrbitProduct f c p x)^m * a = a at eq
    exact mul_right_cancel (eq.trans (one_mul a).symm)
  · intro h
    rw [h, one_mul]

/-- A lifted return is a multiple of the base least period times the group order of
its block product. This also describes zero and nonperiodic cases. -/
theorem isPeriodicPt_skewProductStep_iff_dvd (f : X → X) (c : X → G) (n : ℕ) (x : X) (a : G) :
    IsPeriodicPt (skewProductStep f c) n (x, a) ↔
      minimalPeriod f x * orderOf (skewOrbitProduct f c (minimalPeriod f x) x) ∣ n := by
  have project : Semiconj (Prod.fst : X × G → X) (skewProductStep f c) f := fun _ ↦ rfl
  have block := isPeriodicPt_skewProductStep_mul_iff f c (isPeriodicPt_minimalPeriod f x)
  constructor
  · intro h
    have base : IsPeriodicPt f n x := h.map project
    obtain ⟨m, hm⟩ := isPeriodicPt_iff_minimalPeriod_dvd.mp base
    rw [hm] at h ⊢
    obtain ⟨k, hk⟩ := orderOf_dvd_iff_pow_eq_one.mpr ((block m a).mp h)
    exact ⟨k, by rw [hk, Nat.mul_assoc]⟩
  · rintro ⟨k, rfl⟩
    rw [Nat.mul_assoc]
    apply (block _ a).mpr
    exact orderOf_dvd_iff_pow_eq_one.mp ⟨k, rfl⟩

/-- The lifted least period is the base least period times the order of the
increment product around that base cycle, independently of the group coordinate. -/
theorem minimalPeriod_skewProductStep (f : X → X) (c : X → G) (x : X) (a : G) :
    minimalPeriod (skewProductStep f c) (x, a) =
      minimalPeriod f x * orderOf (skewOrbitProduct f c (minimalPeriod f x) x) := by
  apply Nat.dvd_antisymm
  · exact isPeriodicPt_iff_minimalPeriod_dvd.mp
      ((isPeriodicPt_skewProductStep_iff_dvd f c _ x a).mpr (dvd_refl _))
  · exact (isPeriodicPt_skewProductStep_iff_dvd f c _ x a).mp
      (isPeriodicPt_minimalPeriod (skewProductStep f c) (x, a))

end Function
