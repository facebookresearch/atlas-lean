/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace WantedExt.Economics.LongevityBondWanted

noncomputable def survivorIndex (μ : ℝ → ℝ → ℝ) (u y : ℝ) : ℝ :=
  Real.exp (-(∫ t in (0:ℝ)..u, μ t (y + t)))

noncomputable def cashAccount (C0 : ℝ) (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  C0 * Real.exp (∫ u in (0:ℝ)..t, r u)

noncomputable def zeroCouponBondPrice {Ω : Type*} [m0 : MeasurableSpace Ω]
    (F : Filtration ℝ m0) (Q : Measure Ω) (D : Ω → ℝ) (t : ℝ) : Ω → ℝ :=
  condExp (F.seq t) Q D

noncomputable def longevityBondPrice {Ω : Type*} [m0 : MeasurableSpace Ω]
    (F M : Filtration ℝ m0) (Q : Measure Ω) (D S : Ω → ℝ) (t : ℝ) : Ω → ℝ :=
  condExp (F.seq t ⊔ M.seq t) Q (fun ω => D ω * S ω)

/-- **Longevity bond price under independent interest and mortality.**
Let `μ` be the force of mortality, `S` the survivor index
`S(u, y) = exp (−∫₀ᵘ μ(t, y + t) dt)`, `r` the short rate, `C` the cash account
`C(t) = C(0) exp (∫₀ᵗ r(u) du)`, `F` the interest-rate filtration, `M` the mortality
filtration, and `Q` a probability measure equivalent to the real-world law `P`. The
zero-coupon bond price is the `Q`-conditional expectation given `F t` of the discount
factor `D = C(t) / C(T)`, and the `(T, x)`-longevity bond price is the
`Q`-conditional expectation given `H t = F t ⊔ M t` of `D · S` with `S = S(T, x)`.
If the interest-rate and mortality term structures are independent under `Q`, then
for `t ≤ T` the longevity bond price is the zero-coupon bond price times the
`Q`-conditional expectation of the survivor index given `M t`, up to
`Q`-almost-everywhere equality. The measurability of the discount factor and survivor
index under the respective term-structure `σ`-algebras and their `Q`-integrability are
the source's implicit regularity conditions. The initial cash account value is
strictly positive (`0 < C0`), so the cash account and the discount denominator are
strictly positive. The short rate is `Q`-almost everywhere interval-integrable on
`[0, t]` and `[0, T]`, and the force of mortality along the cohort diagonal is
`Q`-almost everywhere interval-integrable on `[0, T]`, so the defining time integrals
are genuine integrals.

Source: A. J. G. Cairns, D. Blake and K. Dowd, "Pricing death: frameworks for the
valuation and securitization of mortality risk", ASTIN Bulletin 36(1):79-120, 2006,
https://doi.org/10.2143/AST.36.1.2014145, Section 2.1, equations (2.1), (2.3), (2.4)
and (2.5), Assumption 1 and the factorization that follows it. -/
theorem_wanted longevityBond_price_factorization
    {Ω : Type*} [m0 : MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (F M : Filtration ℝ m0)
    (μ : Ω → ℝ → ℝ → ℝ) (r : Ω → ℝ → ℝ) (C0 t T x : ℝ)
    (D S : Ω → ℝ)
    (hD : D = fun ω => cashAccount C0 (r ω) t / cashAccount C0 (r ω) T)
    (hS : S = fun ω => survivorIndex (μ ω) T x)
    (htT : t ≤ T)
    (hC0 : 0 < C0)
    (hrint_t : ∀ᵐ ω ∂Q, IntervalIntegrable (r ω) volume 0 t)
    (hrint_T : ∀ᵐ ω ∂Q, IntervalIntegrable (r ω) volume 0 T)
    (hμint : ∀ᵐ ω ∂Q, IntervalIntegrable (fun s => μ ω s (x + s)) volume 0 T)
    (hequiv : Q.AbsolutelyContinuous P ∧ P.AbsolutelyContinuous Q)
    (hindep : Indep (⨆ s, F.seq s) (⨆ s, M.seq s) Q)
    (hDmeas : Measurable[⨆ s, F.seq s] D)
    (hSmeas : Measurable[⨆ s, M.seq s] S)
    (hDint : Integrable D Q) (hSint : Integrable S Q)
    (hDSint : Integrable (fun ω => D ω * S ω) Q) :
    longevityBondPrice F M Q D S t =ᵐ[Q] fun ω =>
      zeroCouponBondPrice F Q D t ω * condExp (M.seq t) Q S ω

end WantedExt.Economics.LongevityBondWanted
