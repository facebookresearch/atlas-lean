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
# Stability of the disease-free state of the age-structured dengue model

The page's theorem: the disease-free equilibrium `E⁰` of the rescaled age-structured dengue
model, with its parameters frozen at `t⁰`, is locally asymptotically stable when the basic
effective reproduction number `R⁰_eff = L(0)` is below `1`, and unstable when it is above `1`.
Also stated here: Lemma 6.1, which compares `R⁰_eff` with the next-generation number of the
age-independent model, and the analytic properties of the characteristic function `L` on which
the source's proof rests — `L` is strictly decreasing above its pole, tends to `0` at infinity,
and the characteristic equation `L(λ) = 1` has a unique root whose sign is that of
`R⁰_eff - 1`.

## References

* I. Ul Haq and S. Richard, "Age-structured model of dengue transmission dynamics with
  time-varying parameters, and its application to Brazil", arXiv:2511.16179v1 (2025),
  <https://doi.org/10.48550/arXiv.2511.16179>, Section 5 (the Lotka equation and `R⁰_eff`),
  Section 6.2 (Lemma 6.1) and Section 7 (Theorem 7.1 and its proof). Published as *Nonlinear
  Science* 7 (2026), article 100133.
-/

open MeasureTheory Real Set

open Domains.Biology.Epidemiology.AgeStructuredDengueLotka

@[expose] public section

namespace WantedExt.Biology.Epidemiology.AgeStructuredDengueLotkaWanted

/-- **The disease-free state is locally asymptotically stable below the threshold.** When the
basic effective reproduction number `R⁰_eff = L(0)` is below `1`, solutions of the rescaled
system that start close to `E⁰` stay close and converge to it.

Source: I. Ul Haq and S. Richard, "Age-structured model of dengue transmission dynamics with
time-varying parameters, and its application to Brazil", arXiv:2511.16179v1 (2025),
https://doi.org/10.48550/arXiv.2511.16179, Section 7, Theorem 7.1 (local asymptotic stability
of the disease-free equilibrium for `R⁰_eff < 1`). -/
theorem_wanted diseaseFree_stable_of_lt_one {P : FrozenParameters} (hP : IsAdmissible P)
    (t₀ : ℝ) (h : P.basicEffectiveReproductionNumber < 1) :
    IsLyapunovStable P t₀ ∧ IsLocallyAttracting P t₀

/-- **The disease-free state is unstable above the threshold.** When `R⁰_eff` exceeds `1`,
solutions starting arbitrarily close to `E⁰` leave a fixed neighbourhood of it.

Source: I. Ul Haq and S. Richard, "Age-structured model of dengue transmission dynamics with
time-varying parameters, and its application to Brazil", arXiv:2511.16179v1 (2025),
https://doi.org/10.48550/arXiv.2511.16179, Section 7, Theorem 7.1 (instability of the
disease-free equilibrium for `R⁰_eff > 1`). -/
theorem_wanted diseaseFree_unstable_of_one_lt {P : FrozenParameters} (hP : IsAdmissible P)
    (t₀ : ℝ) (h : 1 < P.basicEffectiveReproductionNumber) :
    IsUnstable P t₀

/-- **The next-generation number of the age-independent model.** With constant parameters, no
age structure and no vaccination in the infected block, the basic reproduction number of the
next-generation matrix is the square root of the product of the host-to-vector and
vector-to-host generations, so it differs from the Lotka number, which is the product itself,
away from the threshold `1`.

Source: I. Ul Haq and S. Richard, "Age-structured model of dengue transmission dynamics with
time-varying parameters, and its application to Brazil", arXiv:2511.16179v1 (2025),
https://doi.org/10.48550/arXiv.2511.16179, Section 6.2, Lemma 6.1. -/
theorem_wanted R0_ageIndependent_eq_sqrt {βm βh Sm S μm Nm Nh f κa κs δ μh : ℝ}
    (hβm : 0 ≤ βm) (hβh : 0 ≤ βh) (hSm : 0 ≤ Sm) (hS : 0 ≤ S) (hμm : 0 < μm) (hNm : 0 < Nm)
    (hNh : 0 < Nh) (hf : f ∈ Icc (0 : ℝ) 1) (hκa : 0 < κa + μh) (hκs : 0 < κs + δ + μh) :
    MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
        (ageIndependentF βm βh Sm S Nm Nh f) (ageIndependentV μm κa κs δ μh) =
      √(ageIndependentSquare βm βh Sm S μm Nm Nh f κa κs δ μh)

/-- **The characteristic function decreases.** For admissible data, `L` is strictly decreasing
on `(-Λₘ / Nₘ⁰, ∞)`, where its mosquito factor is positive, and tends to `0` as `λ → ∞`. This
is the first half of the source's proof of Theorem 7.1.

Source: I. Ul Haq and S. Richard, "Age-structured model of dengue transmission dynamics with
time-varying parameters, and its application to Brazil", arXiv:2511.16179v1 (2025),
https://doi.org/10.48550/arXiv.2511.16179, Section 7, the proof of Theorem 7.1 (the derivative
of `L` and its limits). -/
theorem_wanted strictAntiOn_lotkaFunction {P : FrozenParameters} (hP : IsAdmissible P) :
    StrictAntiOn P.lotkaFunction (Ioi (-(P.Λm / P.Nm))) ∧
      Filter.Tendsto P.lotkaFunction Filter.atTop (nhds 0)

/-- **The growth rate and the basic effective reproduction number.** For admissible data the
characteristic equation `L(λ) = 1` has exactly one root `λ*` above the pole, and `λ*` is
negative, zero or positive exactly as `R⁰_eff = L(0)` is below, at or above `1`. This is the
second half of the source's proof of Theorem 7.1: the sign of `λ*` is what its stability
statement is read off.

Source: I. Ul Haq and S. Richard, "Age-structured model of dengue transmission dynamics with
time-varying parameters, and its application to Brazil", arXiv:2511.16179v1 (2025),
https://doi.org/10.48550/arXiv.2511.16179, Section 7, the proof of Theorem 7.1. -/
theorem_wanted existsUnique_growthRate {P : FrozenParameters} (hP : IsAdmissible P) :
    ∃! lam : ℝ, lam ∈ Ioi (-(P.Λm / P.Nm)) ∧ P.lotkaFunction lam = 1 ∧
      ((lam < 0 ↔ P.basicEffectiveReproductionNumber < 1) ∧
        (lam = 0 ↔ P.basicEffectiveReproductionNumber = 1) ∧
        (0 < lam ↔ 1 < P.basicEffectiveReproductionNumber))

end WantedExt.Biology.Epidemiology.AgeStructuredDengueLotkaWanted
