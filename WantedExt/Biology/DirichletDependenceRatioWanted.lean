/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.DirichletDependenceRatio
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory
open scoped ENNReal
open Domains.Biology.ComputationalBiology.DirichletDependenceRatio

namespace WantedExt.Biology.DirichletDependenceRatioWanted

/-- **Dirichlet-marginal dependence ratio of alignment columns.** For the 20 amino acids
(`Fin 20`) and positive symmetric Dirichlet parameters `λ` and `λ′`, integrating the ordered
sample likelihoods gives the single-column and pair Gamma formulas, and their ratio is
`R = P(Dᵢⱼ) / (P(Dᵢ) P(Dⱼ))`. There is a constant `K`, independent of sample size and alignment,
with `|log R - n I| ≤ K log n` for every alignment with `n ≥ 2` retained pairs; thus
`log R = n I + O(log n)`. Here `I` is the empirical mutual information in nats. Marginalizing
the pair model agrees with the single-column model for every ordered sample exactly when
`λ = 20 λ′`.

The existing `Option`-valued alignment model represents gaps by `none`. `pairCount`,
`firstCount`, `secondCount`, and `gapFreeCount` all use the same subset with both residues
present. In particular, `n` counts retained pairs, not rows before gap exclusion. The likelihoods
have no multinomial coefficient because observations are ordered. Positive prior parameters
are the source-backed hypotheses for genuine Dirichlet distributions; empirical cell counts
may be zero.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
https://doi.org/10.1371/journal.pcbi.1000633, PMCID PMC2793430, Materials and Methods,
"Probabilistic model", equations (2)–(5) and the consistency condition after equation (3). -/
theorem_wanted dirichletDependenceRatio_spec (lam lam' : ℝ)
    (hlam : 0 < lam) (hlam' : 0 < lam') :
    (∀ (N : ℕ) (x y : Fin N → Option (Fin 20)),
      let n := gapFreeCount x y
      let Pi := dirichletMarginal (fun _ : Fin 20 => lam) (firstCount x y)
      let Pj := dirichletMarginal (fun _ : Fin 20 => lam) (secondCount x y)
      let Pij := dirichletMarginal (fun _ : Fin 20 × Fin 20 => lam') (pairCount x y)
      Pi = Gamma (20 * lam) / Gamma (n + 20 * lam) *
          ∏ a, Gamma (firstCount x y a + lam) / Gamma lam ∧
      Pj = Gamma (20 * lam) / Gamma (n + 20 * lam) *
          ∏ b, Gamma (secondCount x y b + lam) / Gamma lam ∧
      Pij = Gamma (400 * lam') / Gamma (n + 400 * lam') *
          ∏ p, Gamma (pairCount x y p + lam') / Gamma lam' ∧
      (∫⁻ θ, ∏ a, ENNReal.ofReal (θ a) ^ firstCount x y a
          ∂dirichletMeasure (fun _ : Fin 20 => lam)) = ENNReal.ofReal Pi ∧
      (∫⁻ θ, ∏ b, ENNReal.ofReal (θ b) ^ secondCount x y b
          ∂dirichletMeasure (fun _ : Fin 20 => lam)) = ENNReal.ofReal Pj ∧
      (∫⁻ θ, ∏ p, ENNReal.ofReal (θ (finProdFinEquiv p)) ^ pairCount x y p
          ∂dirichletMeasure (fun _ : Fin 400 => lam')) = ENNReal.ofReal Pij ∧
      dependenceRatio lam lam' x y = Pij / (Pi * Pj)) ∧
    (∃ K : ℝ, ∀ (N : ℕ) (x y : Fin N → Option (Fin 20))
      (h : 2 ≤ gapFreeCount x y),
      |log (dependenceRatio lam lam' x y) -
          gapFreeCount x y * empiricalMI x y (Nat.lt_of_lt_of_le (by decide : 0 < 2) h)| ≤
        K * log (gapFreeCount x y)) ∧
    ((∀ (N : ℕ) (s : Fin N → Fin 20),
      ∑ t : Fin N → Fin 20, dirichletMarginal (fun _ : Fin 20 × Fin 20 => lam')
        (fun p => #{k | (s k, t k) = p}) =
      dirichletMarginal (fun _ : Fin 20 => lam) (fun a => #{k | s k = a})) ↔
      lam = 20 * lam')

end WantedExt.Biology.DirichletDependenceRatioWanted
