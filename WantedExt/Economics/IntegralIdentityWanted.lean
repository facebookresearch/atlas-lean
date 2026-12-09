/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

namespace MathlibExt.Economics.IntegralIdentityWanted

/--
**A difference of products of integrals equals an integral over the ordered triangle.** Let `f`,
`g`, `h` and `z` be real-valued Lebesgue integrable functions on `[a, b]` such that the products
`fg`, `zh`, `fh` and `gz` are integrable. Then the product of the integrals of `fg` and `zh` minus
the product of the integrals of `fh` and `gz` equals the double integral over
`{(s, t) ∈ [a, b]² : s < t}` of `(f(s) z(t) - f(t) z(s)) (g(s) h(t) - g(t) h(s))`. The double
integral is against product Lebesgue measure (`volume` on `ℝ × ℝ`, definitionally the product of
`volume` with itself). No ordering on `a` and `b` is assumed; all integrals are set integrals over
`Set.Icc a b`.

This formulation explicitly assumes Lebesgue integrability of `fg`, `zh`, `fh` and `gz`.

Source: H. Chade, "Matching with noise and the acceptance curse", Journal of Economic Theory
129(1):81–113, 2006, https://doi.org/10.1016/j.jet.2005.01.008 (version read: the typeset journal
article): Section 3.2, Lemma 1 (p. 92), and its proof in the Appendix.
-/
theorem_wanted integral_identity_products_of_integrals
    (a b : ℝ) (f g h z : ℝ → ℝ)
    (hf : MeasureTheory.IntegrableOn f (Set.Icc a b) MeasureTheory.volume)
    (hg : MeasureTheory.IntegrableOn g (Set.Icc a b) MeasureTheory.volume)
    (hh : MeasureTheory.IntegrableOn h (Set.Icc a b) MeasureTheory.volume)
    (hz : MeasureTheory.IntegrableOn z (Set.Icc a b) MeasureTheory.volume)
    (hfg : MeasureTheory.IntegrableOn (fun x => f x * g x) (Set.Icc a b)
      MeasureTheory.volume)
    (hzh : MeasureTheory.IntegrableOn (fun x => z x * h x) (Set.Icc a b)
      MeasureTheory.volume)
    (hfh : MeasureTheory.IntegrableOn (fun x => f x * h x) (Set.Icc a b)
      MeasureTheory.volume)
    (hgz : MeasureTheory.IntegrableOn (fun x => g x * z x) (Set.Icc a b)
      MeasureTheory.volume) :
    (∫ x in Set.Icc a b, f x * g x ∂MeasureTheory.volume) *
        (∫ x in Set.Icc a b, z x * h x ∂MeasureTheory.volume)
      - (∫ x in Set.Icc a b, f x * h x ∂MeasureTheory.volume) *
        (∫ x in Set.Icc a b, g x * z x ∂MeasureTheory.volume)
      = ∫ p in {p : ℝ × ℝ | p ∈ Set.Icc a b ×ˢ Set.Icc a b ∧ p.1 < p.2},
        (f p.1 * z p.2 - f p.2 * z p.1) * (g p.1 * h p.2 - g p.2 * h p.1)
        ∂MeasureTheory.volume

end MathlibExt.Economics.IntegralIdentityWanted
