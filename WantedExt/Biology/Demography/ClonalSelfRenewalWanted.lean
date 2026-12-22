/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Demography.ClonalSelfRenewal.Limits

/-! # Long-time concentration in the two-compartment self-renewal model -/

open Domains.Biology.Demography.ClonalSelfRenewal
open Filter MeasureTheory Set
open scoped Topology

@[expose] public section

namespace WantedExt.Biology.ClonalSelfRenewal

variable {R : Rates} {H : Habitat} {a f g : ℝ → ℝ} {A : ℝ} {u v : ℝ → ℝ → ℝ}

/-- Away from a maximal renewal trait the two densities have a pointwise exponential
bound at almost every trait. The rate and prefactor may depend on the trait: this is
not a uniform exponential estimate across arbitrarily small gaps from the maximum.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Lemma 3 and its proof](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

The clock needs a uniform bound on mature mass, not a bound on the pointwise initial
ratio. For example, initial densities `1` and `x` on `(0,1)` are admissible but have
unbounded ratio `1/x`. The total-mass comparison below avoids this issue. -/
theorem_wanted off_peak_decay (hR : R.Valid) (ha : RenewalProfile H a)
    (hf : InitialDensity H f) (hg : InitialDensity H g) (hA : MaxRenewal H a A)
    (huv : IsSolution R H a f g u v) :
    ∀ᵐ x ∂volume.restrict H.region, a x < A → ∃ C > 0, ∃ c > 0,
      ∀ t ≥ 0, u t x + v t x ≤ C * Real.exp (-c * t)

/-- At a supercritical maximal renewal fraction the two total masses tend to their
positive scalar equilibrium. The estimate of the selection perturbation uses the mass
in each fixed renewal gap, not pointwise convergence alone. Geometry of the maximum
set is not used in that mass estimate (in particular the two-peak case also uses it).

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Theorem 2, proof of Theorem 3 and Corollary 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

A proof route for the uniform upper bounds is to compare total masses instead of the
pointwise ratios in Lemma 4 and Corollary 3. Write `Y = ρ₁ / ρ₂`. The bounds
`ρ₁′ ≤ p(2A−1)ρ₁` and `ρ₂′ ≥ 2p(1−A)ρ₁ − dρ₂` give
`Y′ ≤ (p(2A−1)+d)Y − 2p(1−A)Y²`. The finite positive initial total-mass ratio
and `A < 1` yield `ρ₁ ≤ Cρ₂`, then feedback bounds `ρ₁` and the death term bounds
`ρ₂`. For the persistence lower bound, use a fixed slice with positive initial dividing
mass and renewal bounded strictly above `1/2`. These are routes to the wanted result,
not additional hypotheses. -/
theorem_wanted supercritical_masses (hR : R.Valid) (ha : RenewalProfile H a)
    (hf : InitialDensity H f) (hg : InitialDensity H g) (hA : MaxRenewal H a A)
    (hplus : 1 / 2 < A) (huv : IsSolution R H a f g u v) :
    Tendsto (fun t => mass H (u t)) atTop (𝓝 (dividingEq R A)) ∧
      Tendsto (fun t => mass H (v t)) atTop (𝓝 (matureEq R A))

/-- When the closed habitat has a unique supercritical peak, both populations converge
in the flat distance to the corresponding Dirac mass. The peak can be on the boundary.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Theorem 1(i) and Remark 3](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
theorem_wanted unique_peak (hR : R.Valid) (ha : RenewalProfile H a)
    (hf : InitialDensity H f) (hg : InitialDensity H g) (hA : MaxRenewal H a A)
    (hplus : 1 / 2 < A) (huv : IsSolution R H a f g u v)
    (x : ℝ) (hx : peaks H a A = {x}) :
    FlatLimit H u (fun φ => dividingEq R A * φ x) ∧
      FlatLimit H v (fun φ => matureEq R A * φ x)

/-- A plateau with positive initial dividing mass has a strong density limit. Both
limiting profiles are proportional to the restriction of the initial dividing density,
not to their respective initial densities. Only the plateau inside the open habitat
contributes to the normalizing mass.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Theorem 1(ii), its proof, and Corollary 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

The positive integrable seed condition distinguishes an actual plateau of density from
a maximum set of positive ambient measure that lies entirely on the boundary. -/
theorem_wanted plateau_limit (hR : R.Valid) (ha : RenewalProfile H a)
    (hf : InitialDensity H f) (hg : InitialDensity H g) (hA : MaxRenewal H a A)
    (hplus : 1 / 2 < A) (huv : IsSolution R H a f g u v)
    (hseed : 0 < mass H (plateauSeed H a f A)) :
    L1Limit H u (plateauDensity H a f A (dividingEq R A)) ∧
      L1Limit H v (plateauDensity H a f A (matureEq R A))

/-- Both profiles vanish in `L¹` when maximal renewal is at most one half. At equality
this statement does not claim a uniform positive rate of exponential decay.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Theorem 1(iii)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
theorem_wanted extinction (hR : R.Valid) (ha : RenewalProfile H a)
    (hf : InitialDensity H f) (hg : InitialDensity H g) (hA : MaxRenewal H a A)
    (hhalf : A ≤ 1 / 2) (huv : IsSolution R H a f g u v) :
    L1Limit H u (fun _ => 0) ∧ L1Limit H v (fun _ => 0)

/-- Two supercritical peaks related by a renewal-preserving `C¹` diffeomorphism
both receive positive mass. Their fractions are the same in the two compartments.
The transported weight uses the absolute Jacobian of the inverse, even for a chart
that reverses orientation.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Theorem 3(i) and equations (30)–(33)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
theorem_wanted regular_two_peaks (hR : R.Valid) (ha : RenewalProfile H a)
    (hf : InitialDensity H f) (hg : InitialDensity H g) (hA : MaxRenewal H a A)
    (hplus : 1 / 2 < A) (huv : IsSolution R H a f g u v)
    {x y : ℝ} (hne : x ≠ y) (hpeaks : peaks H a A = {x, y})
    (hcf : ContinuousOn f H.region) (hcg : ContinuousOn g H.region) (hx : 0 < f x) (hy : 0 < f y)
    (E : PeakMatch H a x y) (hd : ContDiffOn ℝ 1 E.chart E.chart.source)
    (hdi : ContDiffOn ℝ 1 E.chart.symm E.chart.target) :
    let q := firstPeakShare (f x) (f y) (deriv E.chart.symm y)
    0 < q ∧ q < 1 ∧
      FlatLimit H u (fun φ => dividingEq R A * (q * φ x + (1 - q) * φ y)) ∧
      FlatLimit H v (fun φ => matureEq R A * (q * φ x + (1 - q) * φ y))

/-- Two equally high supercritical peaks need not both survive. The proof of Theorem 3(ii)
uses an inverse coordinate derivative defined in the target neighborhood, continuous at
the second peak and equal to zero there. The second peak receives all the mass.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Theorem 3(ii) and its proof](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
theorem_wanted vanishing_inverse_jacobian (hR : R.Valid) (ha : RenewalProfile H a)
    (hf : InitialDensity H f) (hg : InitialDensity H g) (hA : MaxRenewal H a A)
    (hplus : 1 / 2 < A) (huv : IsSolution R H a f g u v)
    {x y : ℝ} (hne : x ≠ y) (hpeaks : peaks H a A = {x, y})
    (hcf : ContinuousOn f H.region) (hcg : ContinuousOn g H.region) (hx : 0 < f x) (hy : 0 < f y)
    (E : PeakMatch H a x y) (hdi : DifferentiableOn ℝ E.chart.symm E.chart.target)
    (hj : ContinuousWithinAt (deriv E.chart.symm) E.chart.target y)
    (hz : deriv E.chart.symm y = 0) :
    FlatLimit H u (fun φ => dividingEq R A * φ y) ∧
      FlatLimit H v (fun φ => matureEq R A * φ y)

end WantedExt.Biology.ClonalSelfRenewal
