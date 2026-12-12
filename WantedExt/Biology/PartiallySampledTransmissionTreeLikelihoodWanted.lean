/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.Superspreading
public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory
open MathlibExt.Biology.Epidemiology.Superspreading

namespace WantedExt.Biology.PartiallySampledTransmissionTreeLikelihood

/-- Finite, nonempty rooted plane trees, encoded by consecutive child indices. -/
def IsPlaneTree (nodes : Finset (List ℕ)) : Prop :=
  [] ∈ nodes ∧
    (∀ a ∈ nodes, ∀ b, b.IsPrefix a → b ∈ nodes) ∧
    (∀ a ∈ nodes, ∀ j k : ℕ, j < k → a ++ [k] ∈ nodes → a ++ [j] ∈ nodes)

abbrev PlaneTree := {nodes : Finset (List ℕ) // IsPlaneTree nodes}

abbrev Node (T : PlaneTree) := {a : List ℕ // a ∈ T.val}

noncomputable def children (T : PlaneTree) (u : Node T) : Finset (Node T) := by
  classical
  exact Finset.univ.filter (fun v => v.val ≠ [] ∧ v.val.dropLast = u.val)

/-- Independent offspring probabilities for a complete finite outbreak shape. -/
noncomputable def outbreakMass (R r : ℝ) (T : PlaneTree) : ℝ :=
  ∏ u : Node T, nbPmf R r (children T u).card

/-- The total probability of finite outbreaks in which no case is sampled. -/
noncomputable def exclusionProbability (R r π : ℝ) : ℝ :=
  ∑' T : PlaneTree, outbreakMass R r T * (1 - π) ^ T.val.card

/-- Bernoulli thinning of an offspring law: each child is excluded with probability `ω`.
This is the unconditioned offspring count of a case, before conditioning on its inclusion. -/
noncomputable def includedOffspringProbability (ν : Measure ℕ) (ω : ℝ) (d : ℕ) : ℝ := by
  classical
  exact ∑' k : ℕ, ν.real {k} *
    ∑ S ∈ (Finset.range k).powersetCard d,
      (1 - ω) ^ S.card * ω ^ (k - S.card)

/-- The modified offspring function; unlike the thinned law, it omits `(1 - ω) ^ d`.
The index `m` represents `k - d` in the sum over `k ≥ d`. -/
noncomputable def modifiedOffspring (R r ω : ℝ) (d : ℕ) : ℝ :=
  ∑' m : ℕ, (Nat.choose (d + m) d : ℝ) * nbPmf R r (d + m) * ω ^ m

/-- A density of nonnegative elapsed times, relative to Lebesgue measure. -/
def IsDelayDensity (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ t, 0 ≤ f t) ∧ (∀ t, t < 0 → f t = 0) ∧
    Integrable f volume ∧ (∫ t, f t) = 1

/-- An observed transmission tree. Every node is sampled or has a sampled descendant;
sampling times exist exactly for sampled cases. -/
structure IncludedTree where
  shape : PlaneTree
  infectionTime : Node shape → ℝ
  samplingTime : Node shape → Option ℝ
  included : ∀ u : Node shape, ∃ v : Node shape,
    u.val.IsPrefix v.val ∧ (samplingTime v).isSome = true
  infection_after_parent : ∀ u : Node shape, ∀ v ∈ children shape u,
    infectionTime u ≤ infectionTime v
  sampling_after_infection : ∀ u : Node shape, ∀ t,
    samplingTime u = some t → infectionTime u ≤ t

/-- Embeddings preserve the root, transmission edges, and the order of included siblings.
Nodes outside the image are the unsampled branches removed from the observation. -/
def IsCompletionEmbedding (T L : PlaneTree) (f : Node T → Node L) : Prop :=
  Function.Injective f ∧
    (∀ u, u.val = [] → (f u).val = []) ∧
    (∀ u v : Node T, ∀ j : ℕ, v.val = u.val ++ [j] →
      ∃ k : ℕ, (f v).val = (f u).val ++ [k]) ∧
    (∀ u v w : Node T, ∀ j k : ℕ,
      v.val = u.val ++ [j] → w.val = u.val ++ [k] → j < k →
      (f v).val.getLastD 0 < (f w).val.getLastD 0)

/-- Sum over placements of the observed tree in a full finite outbreak, with all hidden
cases unsampled. This definition uses the original offspring law, not its modification. -/
noncomputable def completionMass (R r π : ℝ) (T L : PlaneTree) : ℝ := by
  classical
  exact outbreakMass R r L * (1 - π) ^ (L.val.card - T.val.card) *
    ∑ f : Node T → Node L, if IsCompletionEmbedding T L f then (1 : ℝ) else 0

noncomputable def samplingFactor (π : ℝ) (σ : ℝ → ℝ) (infection : ℝ)
    (sampling : Option ℝ) : ℝ :=
  match sampling with
  | none => 1 - π
  | some t => π * σ (t - infection)

noncomputable def timingFactor (π : ℝ) (γ σ : ℝ → ℝ) (T : IncludedTree) : ℝ :=
  ∏ u : Node T.shape,
    samplingFactor π σ (T.infectionTime u) (T.samplingTime u) *
      ∏ v ∈ children T.shape u, γ (T.infectionTime v - T.infectionTime u)

/-- The finished-outbreak marginal likelihood density: sum over full finite latent trees
and order-preserving placements, after integrating the independent hidden timing densities.
The root infection time is fixed; no extinction or root-inclusion normalization is applied. -/
noncomputable def finishedTreeLikelihood (R r π : ℝ) (γ σ : ℝ → ℝ)
    (T : IncludedTree) : ℝ :=
  timingFactor π γ σ T * ∑' L : PlaneTree, completionMass R r π T.shape L

/-- Likelihood of a partially sampled transmission tree in a finished outbreak.

Offspring have the existing negative-binomial law with dispersion `r` and mean
`R = r * p / (1 - p)`. Thus the success parameter used by the distribution library is
`1 - p`. Offspring counts, child generation times, sampling indicators, and sampling
delays are independent, as expressed by the full-tree product and Bernoulli thinning.

The exclusion probability satisfies the sampling fixed-point equation. Thinning gives the
included-offspring law, whereas the likelihood uses the modified offspring function without
the thinning factor. The likelihood is a density in the edge generation times and the
observed sampling delays, for each finite plane shape and sampling pattern; it is not a
singleton-event probability. In `samplingFactor`, `none` and `some t` represent `s = 0`
and `s = 1`, respectively, giving the page's two sampling powers without dummy times.
Every observed node has a sampled descendant (possibly itself). Finite latent completions
express a finished outbreak; the statement imposes no subcriticality assumption. For positive
sampling probability an infinite outbreak with no sampled cases has probability zero.

Complete sampling gives zero exclusion probability and the original offspring function.

Source: X. Didelot, C. Fraser, J. Gardy and C. Colijn, "Genomic infectious disease
epidemiology in partially sampled and ongoing outbreaks", Molecular Biology and Evolution
34 (2017), 997–1007, "Basic Epidemiological Model" and "Finished Outbreak Scenario",
Eqs. (2)–(7), https://doi.org/10.1093/molbev/msw275. -/
theorem_wanted partiallySampledTransmissionTreeLikelihood
    (r p π : ℝ) (hr : 0 < r) (hp : 0 < p) (hp_one : p < 1)
    (hπ : 0 < π) (hπ_one : π ≤ 1) :
    let R := r * p / (1 - p)
    let ω := exclusionProbability R r π
    (ω ∈ Set.Icc (0 : ℝ) 1 ∧ ω = (1 - π) * nbPgf R r ω) ∧
    (∀ d : ℕ, includedOffspringProbability (nbOffspring R r) ω d =
      ∑' m : ℕ, (Nat.choose (d + m) d : ℝ) * nbPmf R r (d + m) *
        ω ^ m * (1 - ω) ^ d) ∧
    (∀ γ σ : ℝ → ℝ, IsDelayDensity γ → IsDelayDensity σ → ∀ T : IncludedTree,
      finishedTreeLikelihood R r π γ σ T =
        ∏ u : Node T.shape,
          samplingFactor π σ (T.infectionTime u) (T.samplingTime u) *
            modifiedOffspring R r ω (children T.shape u).card *
              ∏ v ∈ children T.shape u, γ (T.infectionTime v - T.infectionTime u)) ∧
    (π = 1 → ω = 0 ∧ modifiedOffspring R r ω = nbPmf R r)

end WantedExt.Biology.PartiallySampledTransmissionTreeLikelihood
