/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.AgeStructuredDengueLotka

/-!
# The Lotka equation of the age-structured dengue model and its growth rate

The analytic properties of the characteristic function `L` of
`Domains.Biology.Epidemiology.AgeStructuredDengueLotka`: it is strictly decreasing above the
pole `-Λₘ / Nₘ⁰`, it tends to `0` at infinity, and the characteristic equation `L(λ) = 1` has a
unique root `λ*`, whose sign is that of `R - 1` for the basic effective reproduction number
`R = L(0)`. This is the content on which the source's stability theorem rests: the disease-free
state is locally asymptotically stable when `λ* < 0`, that is when `R < 1`, and unstable when
`λ* > 0`.

## References

* I. Ul Haq and S. Richard, "Age-structured model of dengue transmission dynamics with
  time-varying parameters, and its application to Brazil", arXiv:2511.16179v1 (2025),
  <https://doi.org/10.48550/arXiv.2511.16179>, Section 5 (the Lotka equation) and Section 7
  (Theorem 7.6 and its proof: `L` strictly decreasing, its limits, and the growth rate `λ*`
  defined by `L(λ*) = 1`). Published as *Nonlinear Science* 7 (2026), article 100133.
-/

open MeasureTheory Real Set

open Domains.Biology.Epidemiology.AgeStructuredDengueLotka

@[expose] public section

namespace WantedExt.Biology.Epidemiology.AgeStructuredDengueLotkaWanted

/-- **The characteristic function decreases.** For admissible data, `L` is strictly decreasing
on `(-Λₘ / Nₘ⁰, ∞)`, where its mosquito factor is positive, and tends to `0` as `λ → ∞`.

Source: I. Ul Haq and S. Richard, "Age-structured model of dengue transmission dynamics with
time-varying parameters, and its application to Brazil", arXiv:2511.16179v1 (2025),
https://doi.org/10.48550/arXiv.2511.16179, Section 7, the proof of Theorem 7.6 (the derivative
of `L` and its limits). -/
theorem_wanted strictAntiOn_lotkaFunction {P : FrozenParameters} (hP : IsAdmissible P) :
    StrictAntiOn P.lotkaFunction (Ioi (-(P.Λm / P.Nm))) ∧
      Filter.Tendsto P.lotkaFunction Filter.atTop (nhds 0)

/-- **The growth rate and the basic effective reproduction number.** For admissible data the
characteristic equation `L(λ) = 1` has exactly one root `λ*` above the pole, and `λ*` is
negative, zero or positive exactly as the basic effective reproduction number `R = L(0)` is
below, at or above `1`. The source's stability theorem reads the local asymptotic stability of
the disease-free state off the sign of `λ*`: stable when `R < 1`, unstable when `R > 1`.

Source: I. Ul Haq and S. Richard, "Age-structured model of dengue transmission dynamics with
time-varying parameters, and its application to Brazil", arXiv:2511.16179v1 (2025),
https://doi.org/10.48550/arXiv.2511.16179, Section 7, Theorem 7.6 and its proof. -/
theorem_wanted existsUnique_growthRate {P : FrozenParameters} (hP : IsAdmissible P) :
    ∃! lam : ℝ, lam ∈ Ioi (-(P.Λm / P.Nm)) ∧ P.lotkaFunction lam = 1 ∧
      ((lam < 0 ↔ P.basicEffectiveReproductionNumber < 1) ∧
        (lam = 0 ↔ P.basicEffectiveReproductionNumber = 1) ∧
        (0 < lam ↔ 1 < P.basicEffectiveReproductionNumber))

end WantedExt.Biology.Epidemiology.AgeStructuredDengueLotkaWanted
