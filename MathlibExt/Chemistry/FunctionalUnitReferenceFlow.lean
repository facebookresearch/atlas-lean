/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.ExistsUnique
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-!
# Functional unit and reference flow

For a required service amount `s > 0` and service delivered per unit of product `u > 0`
under fixed conditions, the reference flow `s / u` is positive and is the unique
nonnegative product amount `r` satisfying `u * r = s`; an amount is nonnegative and
satisfies `u * r = s` exactly when it equals `s / u`. For a second positive coefficient `v` serving
the same functional unit, the reference flows `s / u` and `s / v` differ exactly when
`u` and `v` differ. The main result is
`MathlibExt.Chemistry.functionalUnit_referenceFlow`.

Sources: WRI and WBCSD, *Product Life Cycle Accounting and Reporting Standard* (2011),
§§6.2 and 6.3.2, “Defining the unit of analysis” (the quotient is the proportional,
single-service case); *Foundations of Chemical and Biological Engineering I*,
“Life Cycle Assessment”, Step 1: Goal Definition and Scoping, paint and shopping-bag examples,
https://pressbooks.bccampus.ca/chbe220/chapter/life-cycle-assessment/.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Chemistry

/-- A functional unit specifies the performance to be delivered: its magnitude and, where
relevant, its quality and duration. Fix one specified service, these performance requirements,
and the studied conditions. In the divisible, proportional, single-service model, let `s > 0`
be the required service amount and `u > 0` the service delivered per unit of product. The
reference flow is the product amount delivering that performance under the law `r ↦ u * r`.

The quotient `s / u` is positive. There is exactly one nonnegative reference amount `r`
satisfying `u * r = s`, and such an `r` is precisely `s / u`. For another positive coefficient
`v` under the same functional unit, the reference amounts `s / u` and `s / v` differ exactly
when `u` and `v` differ.

All amounts are real scalars in fixed unit conventions: `s` is in service units, `u` (and `v`)
is in service units per product unit, and `r` is in product units. Thus the quotient cancels
service units and leaves product units. Comparing the two reference amounts uses a common
product unit. Physical dimensions, quality, and duration are conventions of this model rather
than additional data encoded by the real scalars. Proportionality is assumed; the equation
does not measure `u`, and divisibility of model amounts does not assert that fractional
physical items can be purchased.

Sources: WRI and WBCSD, *Product Life Cycle Accounting and Reporting Standard* (2011),
§§6.2 and 6.3.2, “Defining the unit of analysis” (the quotient is the proportional,
single-service case); *Foundations of Chemical and Biological Engineering I*,
“Life Cycle Assessment”, Step 1: Goal Definition and Scoping, paint and shopping-bag examples,
https://pressbooks.bccampus.ca/chbe220/chapter/life-cycle-assessment/. -/
public theorem functionalUnit_referenceFlow (s u : ℝ) (hs : 0 < s) (hu : 0 < u) :
    0 < s / u ∧
    (∃! r : ℝ, 0 ≤ r ∧ u * r = s) ∧
    (∀ r : ℝ, (0 ≤ r ∧ u * r = s) ↔ r = s / u) ∧
    ∀ v : ℝ, 0 < v → (s / u ≠ s / v ↔ u ≠ v) := by
  have hu' : u ≠ 0 := ne_of_gt hu
  have hs' : s ≠ 0 := ne_of_gt hs
  have hpos : 0 < s / u := div_pos hs hu
  have hmul : u * (s / u) = s := by
    rw [mul_comm, div_mul_cancel₀ _ hu']
  have hmem : 0 ≤ s / u ∧ u * (s / u) = s := ⟨le_of_lt hpos, hmul⟩
  have huniq : ∀ y : ℝ, (0 ≤ y ∧ u * y = s) → y = s / u := by
    intro y hy
    have h1 : u * y = u * (s / u) := by rw [hy.2, hmul]
    exact mul_left_cancel₀ hu' h1
  have hex : ∃! r : ℝ, 0 ≤ r ∧ u * r = s :=
    ExistsUnique.intro _ hmem huniq
  have hchar : ∀ r : ℝ, (0 ≤ r ∧ u * r = s) ↔ r = s / u := by
    intro r
    constructor
    · intro h
      exact huniq r h
    · intro hr
      rw [hr]
      exact hmem
  have hdiff : ∀ v : ℝ, 0 < v → (s / u ≠ s / v ↔ u ≠ v) := by
    intro v hv
    have hv' : v ≠ 0 := ne_of_gt hv
    have heq : s / u = s / v ↔ u = v := by
      rw [div_eq_div_iff hu' hv']
      constructor
      · intro h
        have hvu : v = u := mul_left_cancel₀ hs' h
        exact hvu.symm
      · intro h
        rw [h]
    constructor
    · intro hNe hEq
      exact hNe (heq.mpr hEq)
    · intro hNe hEq
      exact hNe (heq.mp hEq)
  exact ⟨hpos, hex, hchar, hdiff⟩

end MathlibExt.Chemistry
