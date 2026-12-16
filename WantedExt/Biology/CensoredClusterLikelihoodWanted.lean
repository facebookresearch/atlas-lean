/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.Superspreading
public import MathlibExt.Probability.BranchingProcess.TotalProgeny
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.ENat.Basic

@[expose] public section

namespace WantedExt.Biology.CensoredClusterLikelihoodWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Biology.Epidemiology.Superspreading
open MathlibExt.Probability.GaltonWatson
open scoped BigOperators

/-- The finite cluster-size formula for negative-binomial offspring of mean `R₀` and
dispersion `k`, with `s` imported cases and total size `x`: for `x ≥ s` it is
$\frac{ks}{kx+x-s}\binom{kx+x-s}{x-s}\frac{(R_0/k)^{x-s}}{(1+R_0/k)^{kx+x-s}}$,
with the generalized binomial coefficient (real upper argument), and it is `0` for `x < s`.
Read as the probability that a cluster started by `s` cases has total size `x`, founders
included, it requires `R₀ ≥ 0`, `k > 0`, and `s ≥ 1`. -/
noncomputable def nbClusterPmf (R₀ k : ℝ) (s x : ℕ) : ℝ :=
  if s ≤ x then
    k * s / (k * x + x - s) * Ring.choose (k * x + x - s) (x - s) *
      (R₀ / k) ^ (x - s) / (1 + R₀ / k) ^ (k * x + x - s)
  else 0

/-- **Censored outbreak-cluster likelihood for negative-binomial offspring.**
Locations start with positive imported-case counts `s i`. All offspring counts `ξ i n`
are independent with law `nbOffspring R₀ k`. The total cluster size `X i` is specified by
its finite first-passage events: the exploration queue starts at `s i`, remains positive
before time `n`, and is zero at time `n` exactly when `X i = n`. Thus `X i` includes the
founders. Extended natural values allow infinite progeny, so no subcriticality assumption
is needed for these finite-size and censored probabilities.

The finite-size probabilities equal `nbClusterPmf` and the existing first-passage weights
for `nbPmf`. Ended locations `A` contribute exact-size probabilities; growing locations
`B` contribute `P(X i ≥ x i)`, including infinite outcomes. Their likelihood is the joint
observation probability. `Finset.range (x i)` makes the lower-tail sum empty at zero.
As dispersion tends to infinity at fixed mean, the finite-size formula converges to the
existing Poisson first-passage (Borel–Tanner) law, including the mean-zero case.

Sources: A. Endo et al., "Estimating the overdispersion in COVID-19 transmission using
outbreak sizes outside China", Wellcome Open Research (2020), Methods, "Model",
https://doi.org/10.12688/wellcomeopenres.15842.3; S. Blumberg and J. O. Lloyd-Smith,
"Inference of R₀ and transmission heterogeneity from the size distribution of stuttering
chains", PLoS Computational Biology (2013). -/
theorem_wanted censored_cluster_likelihood
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (R₀ k : ℝ) (hR₀ : 0 ≤ R₀) (hk : 0 < k)
    (s x : ι → ℕ) (hs : ∀ i, 1 ≤ s i)
    (A B : Finset ι) (hdisjoint : Disjoint A B) (hcover : A ∪ B = Finset.univ)
    (ξ : ι → ℕ → Ω → ℕ) (X : ι → Ω → ℕ∞)
    (hξlaw : ∀ i n, HasLaw (ξ i n) (nbOffspring R₀ k) P)
    (hindep : iIndepFun (fun j : ι × ℕ => ξ j.1 j.2) P)
    (hXmeas : ∀ i, AEMeasurable (X i) P)
    (htotal : ∀ i, ∀ᵐ ω ∂P, ∀ n : ℕ,
      X i ω = (n : ℕ∞) ↔
        (∑ j : Fin n, ξ i j ω) + s i = n ∧
          IsFirstPassage (s i) n (fun j => ξ i j ω)) :
    (∀ i (n : ℕ), P.real {ω | X i ω = (n : ℕ∞)} = nbClusterPmf R₀ k (s i) n ∧
      nbClusterPmf R₀ k (s i) n = hittingWeight (nbPmf R₀ k) (s i) n) ∧
    (∀ i, P.real {ω | (x i : ℕ∞) ≤ X i ω} =
      1 - ∑ m ∈ Finset.range (x i), nbClusterPmf R₀ k (s i) m) ∧
    (P.real {ω | (∀ i ∈ A, X i ω = (x i : ℕ∞)) ∧
        ∀ i ∈ B, (x i : ℕ∞) ≤ X i ω} =
      (∏ i ∈ A, nbClusterPmf R₀ k (s i) (x i)) *
        ∏ i ∈ B, (1 - ∑ m ∈ Finset.range (x i), nbClusterPmf R₀ k (s i) m)) ∧
    (∀ s₀ : ℕ, 1 ≤ s₀ → ∀ n : ℕ,
      Tendsto (fun κ : ℝ => nbClusterPmf R₀ κ s₀ n) atTop
        (𝓝 (hittingWeight (fun j => (poissonMeasure ⟨R₀, hR₀⟩).real {j}) s₀ n)))

end WantedExt.Biology.CensoredClusterLikelihoodWanted
