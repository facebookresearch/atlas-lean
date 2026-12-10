/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Order

@[expose] public section

namespace MathlibExt.Economics.BlackwellContractionWanted

open scoped BoundedContinuousFunction

/-- **Blackwell's sufficient conditions for a contraction.** Let `X` be a nonempty
subset of `ℝ^ℓ`, and let `B(X)` be the space of all bounded real functions on `X`
with supremum norm `‖f‖∞ = sup_x |f(x)|`. If `T : B(X) → B(X)` preserves pointwise
order and, for a single `0 < β < 1`, satisfies
`T(f + a)(x) ≤ T(f)(x) + β * a` for every `f`, every real `a ≥ 0`, and every `x`,
then `‖T(f) - T(g)‖∞ ≤ β * ‖f - g‖∞` for every `f` and `g`.

Here `ℝ^ℓ` is represented by `Fin ℓ → ℝ`, and `B(X)` by
`WithDiscreteTopology X →ᵇ ℝ`. The discrete copy of `X` makes every function
continuous, so this representation includes all bounded functions without any
continuity assumption on the original state space. Addition of a scalar means
addition of the constant function `BoundedContinuousFunction.const _ a`.

Source: Nancy L. Stokey, Robert E. Lucas Jr., and Edward C. Prescott,
*Recursive Methods in Economic Dynamics*, Harvard University Press, 1989,
Section 3.2, Theorem 3.3 (p. 54), https://doi.org/10.2307/j.ctvjnrt76.
The equality-discounting precursor is David Blackwell, "Discounted Dynamic
Programming", *The Annals of Mathematical Statistics* 36(1):226–235, 1965,
Theorem 5 (p. 232), https://doi.org/10.1214/aoms/1177700285. -/
theorem_wanted blackwell_contraction
    (ℓ : ℕ) (X : Set (Fin ℓ → ℝ)) (hX : X.Nonempty)
    (T : (WithDiscreteTopology X →ᵇ ℝ) → (WithDiscreteTopology X →ᵇ ℝ))
    (β : ℝ) (hβ_pos : 0 < β) (hβ_lt_one : β < 1)
    (hmonotone : ∀ f g : WithDiscreteTopology X →ᵇ ℝ,
      (∀ x, f x ≤ g x) → ∀ x, (T f) x ≤ (T g) x)
    (hdiscount : ∀ (f : WithDiscreteTopology X →ᵇ ℝ) (a : ℝ),
      0 ≤ a → ∀ x,
        (T (f + BoundedContinuousFunction.const (WithDiscreteTopology X) a)) x
          ≤ (T f) x + β * a) :
    ∀ f g : WithDiscreteTopology X →ᵇ ℝ, ‖T f - T g‖ ≤ β * ‖f - g‖

end MathlibExt.Economics.BlackwellContractionWanted
