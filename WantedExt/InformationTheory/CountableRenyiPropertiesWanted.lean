/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.CountableRenyiDivergence
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Batteries.Util.ProofWanted

/-!
# Rényi bounds for countable probability laws

The first three conjuncts are the discrete instances of `one_le_renyiMoment`,
`renyiDiv_nonneg` and `renyiDiv_self`. For orders above one, `renyiMoment_toMeasure_eq_tsum`
identifies the sums in the kernel inequality with the corresponding moments, and
`renyiDiv_toMeasure_eq_log_tsum` gives the logarithmic formula. At order one the sums
use exponent zero, not the out-of-range value of the measure-level `renyiMoment`.

## References

* [A. Rényi, *On Measures of Entropy and Information* (§3, p. 554, (3.3))][renyi1961measures].
* [I. Mironov, *Rényi Differential Privacy* (§III, pp. 3–5; Appendix, p. 12)][mironov2017rdpv3].
-/

public section

open scoped ENNReal

namespace MathlibExt.InformationTheory.RenyiDivergence

/-- For PMFs `p, q` on a countable discrete space `X` and real `α > 1`, the order-`α` moment
is at least one, the divergence in nats is nonnegative, and the divergence from `p` to
itself is zero. Applying the same kernel into a countable discrete space `Y` to both laws
cannot increase the atomic moment at any real order `β ≥ 1` or the divergence at `α`.
The moment sums use extended nonnegative arithmetic, with zeroth powers equal to one at
`β = 1`. The divergence bound also holds for pushforwards by any function `X → Y`.

If the conditional divergence from `K x` to `L x` at `α` is at most a real `B` on the
support of `p`, the divergence between the joint laws obtained by retaining the first draw
and sampling the second from the respective kernel is at most `Dα(p ∥ q) + B`.

Source: [I. Mironov, *Rényi Differential Privacy* (§III, Definition 3, p. 3, post-processing
and Proposition 1, pp. 4–5; Appendix, Proposition 8, p. 12)][mironov2017rdpv3], for the
normalization, divergence inequalities and adaptive mechanism argument. The source does not
prove the order-one atomic moment statement or state the conditional bound only on the first
law's support. [A. Rényi, *On Measures of Entropy and Information* (§3, p. 554,
(3.3))][renyi1961measures] gives the finite formula in bits with positive reference masses. -/
theorem_wanted renyiDiv_countable_properties {X Y : Type*} [Countable X] [Countable Y]
    (p q : PMF X) {α : ℝ} (hα : 1 < α) :
    letI : MeasurableSpace X := ⊤
    letI : MeasurableSpace Y := ⊤
    1 ≤ renyiMoment p.toMeasure q.toMeasure α ∧
    0 ≤ renyiDiv p.toMeasure q.toMeasure α ∧
    renyiDiv p.toMeasure p.toMeasure α = 0 ∧
    (∀ (K : X → PMF Y) (β : ℝ), 1 ≤ β →
      (∑' y, p.bind K y * (p.bind K y / q.bind K y) ^ (β - 1)) ≤
        ∑' x, p x * (p x / q x) ^ (β - 1)) ∧
    (∀ K : X → PMF Y, renyiDiv (p.bind K).toMeasure (q.bind K).toMeasure α ≤
      renyiDiv p.toMeasure q.toMeasure α) ∧
    (∀ f : X → Y, renyiDiv (p.map f).toMeasure (q.map f).toMeasure α ≤
      renyiDiv p.toMeasure q.toMeasure α) ∧
    (∀ (K L : X → PMF Y) (B : ℝ),
      (∀ x ∈ p.support, renyiDiv (K x).toMeasure (L x).toMeasure α ≤ (B : EReal)) →
      renyiDiv (p.bind fun x => (K x).map (Prod.mk x)).toMeasure
        (q.bind fun x => (L x).map (Prod.mk x)).toMeasure α ≤
          renyiDiv p.toMeasure q.toMeasure α + (B : EReal))

end MathlibExt.InformationTheory.RenyiDivergence
