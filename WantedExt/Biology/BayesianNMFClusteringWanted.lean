/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.MutationalSignatures.ARDNMF
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Topology.Order.LocalExtr

/-! # Bayesian NMF soft clustering of pleiotropic variants -/

@[expose] public section

namespace WantedExt.Biology.BayesianNMFClusteringWanted

open Cslib.Bioinformatics.MutationalSignatures.ARDNMF

/-- A trait and its direction: `true` is positive and `false` is negative. -/
abbrev SignedTrait (T : ℕ) := Fin T × Bool

/-- The association of variant `m` with trait `t`: the z-score `β / se` divided by `√n`,
where `β` is aligned to the disease-risk allele, `se` is the variant-specific standard error
and `n` is the study's mean sample size for the trait. The domain is `se > 0` and `n > 0`;
where `se = 0` or `n ≤ 0` a denominator is `0` and the value is `0`. Udler et al. (2018),
Materials and methods: the alignment to the risk allele is from "Variant and trait selection",
and the scaling by the square root of the study size from "bNMF clustering". -/
noncomputable def associations {M T : ℕ} (beta se : Fin M → Fin T → ℝ)
    (n : Fin T → ℝ) (m : Fin M) (t : Fin T) : ℝ :=
  (beta m t / se m t) / Real.sqrt (n t)

/-- The sign split of the associations `Z`: for each trait `t`, the positive column
`max(Z_t, 0)` and the negative column `max(−Z_t, 0)`, that is, the negative z-scores multiplied
by `−1` and zero otherwise. Udler et al. (2018), Materials and methods, "bNMF clustering". -/
noncomputable def signSplit {M T : ℕ} (Z : Fin M → Fin T → ℝ)
    (m : Fin M) (d : SignedTrait T) : ℝ :=
  if d.2 then max (Z m d.1) 0 else max (-Z m d.1) 0

/-- Variant weights, signed-trait weights, and shared component variances, with an initial
capacity of `K` components before pruning. -/
abbrev Factors (M T K : ℕ) :=
  (Fin M → Fin K → ℝ) × (Fin K → SignedTrait T → ℝ) × (Fin K → ℝ)

/-- Nonnegative factors and positive shared variances. -/
def Admissible {M T K : ℕ} (p : Factors M T K) : Prop :=
  (∀ m k, 0 ≤ p.1 m k) ∧ (∀ k d, 0 ≤ p.2.1 k d) ∧ ∀ k, 0 < p.2.2 k

/-- The squared Frobenius reconstruction error, using the NMF reconstruction. -/
noncomputable def squaredError {M T K : ℕ} (X : Fin M → SignedTrait T → ℝ)
    (p : Factors M T K) : ℝ :=
  ∑ m, ∑ d, (X m d - recon p.1 p.2.1 m d) ^ 2

/-- The sum of the squared weights of column `k` of `W` and row `k` of `H`, the quantity
the half-normal priors penalize. -/
noncomputable def componentEnergy {M T K : ℕ} (p : Factors M T K) (k : Fin K) : ℝ :=
  (∑ m, p.1 m k ^ 2) + ∑ d, p.2.1 k d ^ 2

/-- Twice the log-variance coefficient for `M` variants and `T` traits (`2T` signed-trait
columns), half-normal factors and an inverse-gamma hyperprior of shape `a`:
`M + 2T + 2a + 2`. -/
def relevanceDenominator (M T : ℕ) (a : ℝ) : ℝ :=
  (M : ℝ) + 2 * (T : ℝ) + 2 * a + 2

/-- The updated variance `(‖W_k‖² + ‖H_k‖² + 2b) / (M + 2T + 2a + 2)` for inverse-gamma
shape `a` and scale `b`, where `W_k` is column `k` of `W` and `H_k` is row `k` of `H`:
Tan–Févotte's relevance update with the half-normal regulariser `‖x‖²/2`. -/
noncomputable def varianceUpdate {M T K : ℕ} (a b : ℝ) (p : Factors M T K)
    (k : Fin K) : ℝ :=
  relevance (fun m k => p.1 m k ^ 2) (fun k d => p.2.1 k d ^ 2)
    (2 * b) (relevanceDenominator M T a) k

/-- The floor `2b / (M + 2T + 2a + 2)`, Tan–Févotte's `b / c` with `c = (M + 2T)/2 + a + 1`.
(Remark, not stated by any declaration here: when `M + 2T + 2a + 2 > 0` it bounds the updated
variance from below, as the squared weights are nonnegative.) -/
noncomputable def varianceFloor (M T : ℕ) (a b : ℝ) : ℝ :=
  2 * b / relevanceDenominator M T a

/-- Negative log posterior up to an additive constant, for Gaussian noise of variance `phi`,
half-normal factors of shared variance `lambda`, and inverse-gamma shape `a`, scale `b`. -/
noncomputable def objective {M T K : ℕ} (X : Fin M → SignedTrait T → ℝ)
    (phi a b : ℝ) (p : Factors M T K) : ℝ :=
  squaredError X p / (2 * phi) + ∑ k,
    ((componentEnergy p k + 2 * b) / (2 * p.2.2 k) +
      (relevanceDenominator M T a / 2) * Real.log (p.2.2 k))

/-- Conditional half-normal density `lambda^(-1/2) exp(-x² / (2 lambda))`, with `lambda` the
variance of the underlying normal and only the constant `sqrt(2 / pi)` omitted. Its domain is
`x ≥ 0`, `lambda > 0`. -/
noncomputable def halfNormalKernel (lambda x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * lambda) - Real.log lambda / 2)

/-- Inverse-gamma density with only its constant `b ^ a / Gamma(a)` omitted.
Its domain is `lambda > 0`, for shape `a > 0` and scale `b > 0`. -/
noncomputable def inverseGammaKernel (a b lambda : ℝ) : ℝ :=
  Real.exp (-(a + 1) * Real.log lambda - b / lambda)

/-- Gaussian likelihood with noise variance `phi`, times conditionally independent
half-normal factor priors with shared variances `lambda_k` and independent inverse-gamma
hyperpriors of shape `a` and scale `b`. Constants independent of the factors are omitted;
the factors range over `Admissible`. -/
noncomputable def posteriorKernel {M T K : ℕ} (X : Fin M → SignedTrait T → ℝ)
    (phi a b : ℝ) (p : Factors M T K) : ℝ :=
  Real.exp (-squaredError X p / (2 * phi)) * ∏ k,
    ((∏ m, halfNormalKernel (p.2.2 k) (p.1 m k)) *
      (∏ d, halfNormalKernel (p.2.2 k) (p.2.1 k d))) *
        inverseGammaKernel a b (p.2.2 k)

/-- Components strictly above the variance floor survive pruning. -/
noncomputable def activeComponents {M T K : ℕ} (a b : ℝ)
    (p : Factors M T K) : Finset (Fin K) := by
  classical
  exact Finset.univ.filter fun k => varianceFloor M T a b < p.2.2 k

/-- The number of restart fits, in a finite family, whose surviving cluster count is
`count`. -/
noncomputable def countFrequency {M T K R : ℕ} (a b : ℝ)
    (runs : Fin R → Factors M T K) (count : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun r => (activeComponents a b (runs r)).card = count).card

/-- Highest-weight indices: fewer than `q` indices have strictly greater weight.
All ties at the cutoff are retained. -/
noncomputable def topWeights {ι : Type*} [Fintype ι] (q : ℕ) (weight : ι → ℝ) :
    Finset ι := by
  classical
  exact Finset.univ.filter fun i => (Finset.univ.filter fun j => weight i < weight j).card < q

/-- Restart fits, the retained restart, and each component's variant and signed-trait
interpretations. In an output meeting the specification of `bayesianNMFClustering`, pruned
components have empty interpretations. -/
abbrev ClusteringOutput (M T K R : ℕ) :=
  (Fin R → Factors M T K) × Fin R ×
    (Fin K → Finset (Fin M)) × (Fin K → Finset (SignedTrait T))

/-- Bayesian NMF soft clustering of disease-associated variants from pleiotropic GWAS
associations. The effects `beta` are aligned to the disease-risk allele; positive standard
errors and positive trait-wise mean study sizes give `Z = (beta / se) / sqrt(n)`. Splitting
each trait into positive and negative directions gives nonnegative `X` and recovers `Z`
exactly by subtraction.

Each realized random initialization in the finite, nonempty family `starts`, with
nonnegative factors and positive variances, yields an admissible local MAP fit of `X ≈ W H`
with objective no greater than its starting value.
Here MAP fits are local optima of the nonconvex posterior, as in the random-restart fitting
procedure. Gaussian noise has variance `phi > 0`; independent half-normal factor entries
share variance `lambda_k`, with independent inverse-gamma hyperpriors of shape `a > 0`
and scale `b > 0`. Up to constants independent of the factors, the posterior is
`posteriorKernel = exp(-objective)`, where the objective has the loss term `SE / (2 phi)`,
with `SE` the squared Frobenius reconstruction error, and
`(energy_k + 2b) / (2 lambda_k) + ((M + 2T) / 2 + a + 1) log(lambda_k)` per component.

Each component variance is a fixed point of the relevance update
`(energy_k + 2b) / (M + 2T + 2a + 2)`. Variances reach their floor
`2b / (M + 2T + 2a + 2)` precisely for zero components, which are discarded without
changing the reconstruction. The retained run has a most frequently selected surviving
cluster count and the greatest posterior among runs with that count. Modal counts and
best fits may tie; any tied choice is allowed. Each retained cluster is interpreted by
its `qVariants` highest-weight variants and `qTraits` highest-weight signed trait
directions, retaining ties. Dimensions, restart count, and interpretation cutoffs are
positive; starts are realized draws, with no specified distribution or convergence claim.

Sources: M. S. Udler et al., "Type 2 diabetes genetic loci informed by multi-trait
associations point to disease mechanisms and subtypes: a soft clustering analysis",
PLoS Medicine (2018), e1002654, Materials and methods, "Variant and trait selection"
and "bNMF clustering", https://doi.org/10.1371/journal.pmed.1002654;
V. Y. F. Tan and C. Févotte, "Automatic relevance determination in nonnegative matrix
factorization with the beta-divergence", IEEE TPAMI 35 (2013), 1592–1605,
https://doi.org/10.1109/TPAMI.2012.240. -/
public def_wanted bayesianNMFClustering (M T K R qVariants qTraits : ℕ)
    (hM : 0 < M) (hT : 0 < T) (hK : 0 < K) (hR : 0 < R)
    (hqVariants : 0 < qVariants) (hqTraits : 0 < qTraits)
    (beta se : Fin M → Fin T → ℝ) (n : Fin T → ℝ)
    (hse : ∀ m t, 0 < se m t) (hn : ∀ t, 0 < n t)
    (phi a b : ℝ) (hphi : 0 < phi) (ha : 0 < a) (hb : 0 < b)
    (starts : Fin R → Factors M T K) (hstarts : ∀ r, Admissible (starts r)) :
    {out : ClusteringOutput M T K R //
      let Z := associations beta se n
      let X := signSplit Z
      let runs := out.1
      let selected := out.2.1
      let fit := runs selected
      let active := activeComponents a b fit
      (∀ m d, 0 ≤ X m d) ∧
      (∀ m t, Z m t = X m (t, true) - X m (t, false)) ∧
      (∀ p : Factors M T K,
        posteriorKernel X phi a b p = Real.exp (-objective X phi a b p)) ∧
      (∀ r, Admissible (runs r) ∧
        IsLocalMinOn (objective X phi a b) {p | Admissible p} (runs r) ∧
        objective X phi a b (runs r) ≤ objective X phi a b (starts r) ∧
        ∀ k, (runs r).2.2 k = varianceUpdate a b (runs r) k ∧
          varianceFloor M T a b ≤ (runs r).2.2 k ∧
          ((runs r).2.2 k = varianceFloor M T a b ↔
            (∀ m, (runs r).1 m k = 0) ∧ ∀ d, (runs r).2.1 k d = 0)) ∧
      (∀ m d, (∑ k ∈ active, fit.1 m k * fit.2.1 k d) = recon fit.1 fit.2.1 m d) ∧
      (∀ count : ℕ, countFrequency a b runs count ≤ countFrequency a b runs active.card) ∧
      (∀ r, (activeComponents a b (runs r)).card = active.card →
        objective X phi a b fit ≤ objective X phi a b (runs r)) ∧
      (∀ k, out.2.2.1 k =
        if k ∈ active then topWeights qVariants (fun m => fit.1 m k) else ∅) ∧
      (∀ k, out.2.2.2 k =
        if k ∈ active then topWeights qTraits (fit.2.1 k) else ∅)}

end WantedExt.Biology.BayesianNMFClusteringWanted
