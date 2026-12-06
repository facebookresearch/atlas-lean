/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Domains.Biology.Ecology.BevertonHoltCushingHenson
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Tactic.Ring

/-!
# Global convergence of the autonomous Beverton–Holt equation

Every positive orbit with inherent growth `ν > 1` and constant carrying capacity `K > 0`
converges to `K`.

## References

* S. Elaydi and R. J. Sacker, "Nonautonomous Beverton–Holt equations and the
  Cushing–Henson conjectures", J. Difference Equ. Appl. 11 (2005) 337–346.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.BevertonHoltCushingHensonWanted

open Domains.Biology.Ecology.BevertonHoltCushingHenson (orbit)

open Filter Topology

/-- **Global convergence of the autonomous Beverton–Holt equation**: for `ν > 1`, `K > 0` and
`x₀ > 0`, the solution with constant carrying capacity `K` converges to `K`.

Source: Elaydi and Sacker (2005, J. Difference Equ. Appl.), §1. -/
public theorem tendsto_orbit_const {ν K x₀ : ℝ} (hν : 1 < ν) (hK : 0 < K)
    (hx₀ : 0 < x₀) :
    Tendsto (orbit ν (fun _ => K) x₀) atTop (𝓝 K)
    := by
  have hν₀ : ν ≠ 0 := (zero_lt_one.trans hν).ne'
  have hfixed (n : ℕ) : orbit ν (fun _ => K) K n = K := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Domains.Biology.Ecology.BevertonHoltCushingHenson.orbit_succ, ih]
        have hden : K + (ν - 1) * K = ν * K := by ring
        rw [hden, mul_div_cancel_left₀ _ (mul_ne_zero hν₀ hK.ne')]
  obtain ⟨y₀, _, _, huniq, hlim⟩ :=
    Domains.Biology.Ecology.BevertonHoltCushingHenson.exists_unique_periodic_attractor
      hν (p := 1) (by decide) (K := fun _ => K) (fun _ => hK) (fun _ => rfl)
  have hKy : K = y₀ := huniq K hK (by intro n; rw [hfixed, hfixed])
  subst y₀
  simpa only [hfixed, sub_add_cancel, zero_add] using (hlim x₀ hx₀).add_const K

end WantedExt.Biology.Ecology.BevertonHoltCushingHensonWanted
