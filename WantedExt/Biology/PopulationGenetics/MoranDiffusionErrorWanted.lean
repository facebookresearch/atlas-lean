/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Diffusion.SelectionMutationMartingaleProblem
public import Domains.Biology.PopulationGenetics.MoranImmigration
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Order-`1 / J` error of the Wright–Fisher diffusion approximation of the Moran model

A Moran population of `J` individuals with weak selection `s = s' / J` and weak immigration
`m = m' / J` from a pool with a fraction `p` of type 1 (`MoranImmigration.expectation`) is
approximated, after `n` steps, by the Wright–Fisher diffusion with generator
`x (1 - x) ∂² + (s' x (1 - x) + m' (p - x)) ∂` at time `n / J²`, that is, by a solution `W` of
the martingale problem for the Wright–Fisher diffusion with selection `s' / 2` and mutation rates
`m' p`, `m' (1 - p)` (`Diffusion.IsSelectionMutationSolution`) at time `2 n / J²`. Gackou,
Guillin and Personne bound the difference of the expectations of a `C⁴` test function `f`, with
`t = n / J²`, by `a (e^{b t} - 1) ((‖f'‖ + ‖f''‖) / J + K (‖f'‖ + ‖f''‖ + ‖f'''‖ + ‖f⁗‖) / J²)`,
and by `a (t + 1) ((‖f'‖ + ‖f''‖) / J + (‖f'‖ + ‖f''‖ + ‖f'''‖ + ‖f⁗‖) / J²)` when immigration
dominates selection, `m' > |s'|`, with the supremum norms over `[0, 1]`.

Source: G. Gackou, A. Guillin and A. Personne, "Quantitative approximation of the discrete Moran
process by a Wright–Fisher diffusion", J. Math. Biol. 81 (2020), 575–602,
doi:10.1007/s00285-020-01520-y; a version of it is Chapter 4 of G. Gackou, "Limites en grande
population du modèle de Moran et chaines de Markov bifurcantes", PhD thesis, Université Clermont
Auvergne (2021), tel-03663404: Section 4.3 (model) and Theorem 4.4.1, with Lemma 4.4.6 and
Proposition 4.4.7; preprint arXiv:1905.04040, Section 2 and Theorem 1.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace WantedExt.Biology.PopulationGenetics.MoranDiffusionErrorWanted

open Domains.Biology.PopulationGenetics.MoranImmigration (expectation)
open Domains.Biology.PopulationGenetics.Diffusion (IsSelectionMutationSolution)

/-- **Order-`1 / J` error of the Wright–Fisher diffusion approximation of the Moran model with
weak selection and immigration** (Gackou, Guillin and Personne; Theorem 4.4.1 in Chapter 4 of
Gackou's thesis, its version of their article).

Let `s' ∈ ℝ` and `m' ≥ 0`. For `p ∈ (0, 1)` and `J` individuals, let `X^J` be the Moran model
with immigration and selection with selection `s = s' / J`, immigration probability `m = m' / J`
and a fraction `p` of type 1 in the pool: from a frequency `x ∈ I_J = {0, 1 / J, …, 1}` of type 1
it moves to `x + 1 / J` with probability `(1 - x) (m p + (1 - m) x (1 + s) / (1 + x s))`, to
`x - 1 / J` with probability `x (m (1 - p) + (1 - m) (1 - x (1 + s) / (1 + x s)))`, and stays at
`x` otherwise, and `E_x[f(X^J_n)] = MoranImmigration.expectation J s m p n f x` is the
expectation of `f` after `n` steps from `x`. The approximating diffusion `Y^J` has generator
`J⁻² (x (1 - x) ∂² + (s' x (1 - x) + m' (p - x)) ∂)`; this is `2 / J²` times
`selectionMutationGenerator (s' / 2) (m' p) (m' (1 - p))`, so `Y^J_τ = W_{2τ / J²}` for a
solution `W` of the martingale problem for the Wright–Fisher diffusion with selection `s' / 2`
and mutation rates `m' p` towards type 1 and `m' (1 - p)` away from it
(`IsSelectionMutationSolution`), and `E_x[f(Y^J_n)] = E[f(W_{2n / J²})]` for such a solution
started at `x`, on any probability space and with respect to any filtration (the martingale
problem is well posed, by Ethier and Kurtz 1986, Chapters 4, 8 and 10, so this expectation does
not depend on the solution). Write `t = n / J²` for the corresponding time of the rescaled diffusion
`Z_t = Y^J_{J² t}`, whose generator `x (1 - x) ∂² + (s' x (1 - x) + m' (p - x)) ∂` does not depend
on `J`. Let `f : ℝ → ℝ` be of class `C⁴` (only its values on `[0, 1]` enter, and a `C⁴` function
on `[0, 1]` extends to one on `ℝ`), and let `M₁, …, M₄` bound `|f'|, …, |f⁗|` on `[0, 1]` (the
supremum norms of the derivatives are the least such bounds).

1. There are `J₀ ∈ ℕ` and `a, b, K > 0`, depending only on `s'` and `m'`, such that for every
   `p ∈ (0, 1)`, every `J ≥ J₀`, every such `f` and bounds `M₁, …, M₄`, every `n ∈ ℕ`, every
   `x ∈ I_J` and every solution `W` started at `x` (almost surely),
   `|E_x[f(X^J_n)] - E_x[f(Y^J_n)]| ≤ a (e^{b t} - 1) ((M₁ + M₂) / J + K (M₁ + M₂ + M₃ + M₄) / J²)`.
2. If moreover `m' > |s'|` (immigration dominates selection), there are `J₀ ∈ ℕ` and `a > 0`,
   depending only on `s'` and `m'`, such that, with the same quantifiers,
   `|E_x[f(X^J_n)] - E_x[f(Y^J_n)]| ≤ a (t + 1) ((M₁ + M₂) / J + (M₁ + M₂ + M₃ + M₄) / J²)`.

So for a fixed time horizon, `n ≤ T J²`, the error is `O(1 / J)`, growing at most exponentially
in time, and linearly when `m' > |s'|`. Theorem 4.4.1 states the bounds for `n = ⌊t J²⌋` with
`t ∈ [0, T]`; as they increase with `t`, this is the same as stating them for every `n` with
`t = n / J²`. It writes the derivative norms as maxima over the grid `I_J`; its proof bounds the
derivatives on `[0, 1]` (Lemma 4.4.6 and Proposition 4.4.7), as here, and with maxima over `I_J`
the bound fails: for `f(y) = sin⁵(π J y)` the first four derivatives vanish on `I_J`, so it would
force `E_x[f(Y^J_n)] = E_x[f(X^J_n)] = 0`, whereas `E_0[f(Y^J_1)] ≈ 0.0158` for `J = 10`,
`s' = 0`, `m' = 1` and `p = 1 / 2`. The preprint (arXiv:1905.04040, Theorem 1) states the bounds
as `(‖f'‖_J + ‖f''‖_J) a e^{bn} / J + o(1 / J)` and `(‖f'‖_J + ‖f''‖_J) a n / J + o(1 / J)`.

Source: G. Gackou, PhD thesis, Université Clermont Auvergne (2021), tel-03663404, Chapter 4,
Section 4.3 and Theorem 4.4.1, a version of G. Gackou, A. Guillin and A. Personne, "Quantitative
approximation of the discrete Moran process by a Wright–Fisher diffusion", J. Math. Biol. 81
(2020), 575–602, doi:10.1007/s00285-020-01520-y; preprint arXiv:1905.04040, Theorem 1. -/
theorem_wanted moran_diffusionApproximation_error (s' m' : ℝ) (hm' : 0 ≤ m') :
    (∃ J₀ : ℕ, ∃ a b K : ℝ, 0 < a ∧ 0 < b ∧ 0 < K ∧
      ∀ p ∈ Ioo (0 : ℝ) 1, ∀ J : ℕ, J₀ ≤ J →
      ∀ f : ℝ → ℝ, ContDiff ℝ 4 f → ∀ M : ℕ → ℝ,
      (∀ k ∈ Finset.Icc 1 4, ∀ y ∈ Icc (0 : ℝ) 1, |iteratedDeriv k f y| ≤ M k) →
      ∀ n i : ℕ, i ≤ J →
      ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω)
        [IsProbabilityMeasure μ] (W : ℝ≥0 → Ω → ℝ),
        IsSelectionMutationSolution (s' / 2) (m' * p) (m' * (1 - p)) ℱ μ W →
        (∀ᵐ ω ∂μ, W 0 ω = i / J) →
        |expectation J (s' / J) (m' / J) p n f (i / J) -
            ∫ ω, f (W (2 * n / J ^ 2) ω) ∂μ| ≤
          a * (Real.exp (b * (n / J ^ 2)) - 1) *
            ((M 1 + M 2) / J + K * (M 1 + M 2 + M 3 + M 4) / J ^ 2)) ∧
    (|s'| < m' →
      ∃ J₀ : ℕ, ∃ a : ℝ, 0 < a ∧
      ∀ p ∈ Ioo (0 : ℝ) 1, ∀ J : ℕ, J₀ ≤ J →
      ∀ f : ℝ → ℝ, ContDiff ℝ 4 f → ∀ M : ℕ → ℝ,
      (∀ k ∈ Finset.Icc 1 4, ∀ y ∈ Icc (0 : ℝ) 1, |iteratedDeriv k f y| ≤ M k) →
      ∀ n i : ℕ, i ≤ J →
      ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω)
        [IsProbabilityMeasure μ] (W : ℝ≥0 → Ω → ℝ),
        IsSelectionMutationSolution (s' / 2) (m' * p) (m' * (1 - p)) ℱ μ W →
        (∀ᵐ ω ∂μ, W 0 ω = i / J) →
        |expectation J (s' / J) (m' / J) p n f (i / J) -
            ∫ ω, f (W (2 * n / J ^ 2) ω) ∂μ| ≤
          a * (n / J ^ 2 + 1) * ((M 1 + M 2) / J + (M 1 + M 2 + M 3 + M 4) / J ^ 2))

end WantedExt.Biology.PopulationGenetics.MoranDiffusionErrorWanted
