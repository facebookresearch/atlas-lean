/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.MutualExclusivity
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Identifiability of the generative mutual exclusivity model

Szczurek and Beerenwinkel's Proposition 1 on the generative mutual exclusivity model of
`Domains.Biology.CancerGenomics.MutualExclusivity`, with coverage `γ`, impurity `δ`, false
positive rate `α` and false negative rate `β`: for patterns of enough genes, the four parameters
are identifiable from the distribution of the data. The source proves it by showing that the
Jacobian of the map from the parameters to the probabilities of the observed rows has full rank
at generic parameter values, which is the statement recorded here.

## References

* E. Szczurek and N. Beerenwinkel, *Modeling mutual exclusivity of cancer mutations*, PLoS
  Computational Biology 10 (2014), e1003503, <https://doi.org/10.1371/journal.pcbi.1003503>,
  Results ("Modeling and testing for mutual exclusivity", Proposition 1) and Text S1
  ("Identifiability of the mutual exclusivity model").
-/

open MeasureTheory
open Domains.Biology.CancerGenomics.MutualExclusivity

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.MutualExclusivityWanted

/-- **Generic local identifiability of the mutual exclusivity model** (Szczurek and
Beerenwinkel, Proposition 1). For a pattern of `n ≥ 4` genes, at almost every parameter point
`θ = (γ, δ, α, β)` (`θ 0 = γ`, `θ 1 = δ`, `θ 2 = α`, `θ 3 = β`) of the open cube `(0, 1)⁴`, for
Lebesgue measure, the derivative at `θ` of the map `θ ↦ (p₀, …, pₙ)` sending the parameters to
the row-count likelihoods (`rowProbabilityMap`) is injective: the Jacobian matrix of partial
derivatives `∂pₖ/∂θⱼ` has full rank `4`. Since `pₖ` is the probability of every observed row with
`k` ones (`rowLikelihood_eq_rowCountLikelihood`), the four parameters are then locally
identifiable from the distribution of the data at generic parameter values. This is the form of
identifiability that the source's proof establishes, from the Jacobian's rows for
`k = 0, 1, n - 1, n`. The statement takes `n ≥ 4`: the `n + 1` row-count likelihoods satisfy the
linear relation `∑ₖ C(n, k) pₖ = 1` (`sum_choose_mul_rowCountLikelihood`), so the Jacobian has
rank at most `n`.

Source: E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Results,
Proposition 1, and Text S1, "Identifiability of the mutual exclusivity model". -/
public theorem_wanted rowProbabilityMap_fderiv_injective_ae (n : ℕ) (hn : 4 ≤ n) :
    ∀ᵐ θ ∂(volume : Measure (Fin 4 → ℝ)), (∀ j, θ j ∈ Set.Ioo (0 : ℝ) 1) →
      Function.Injective (fderiv ℝ (rowProbabilityMap n) θ)

end WantedExt.Biology.CancerGenomics.MutualExclusivityWanted
