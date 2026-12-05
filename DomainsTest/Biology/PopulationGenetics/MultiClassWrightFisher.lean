/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.MultiClassWrightFisher
public import Mathlib.Probability.UniformOn
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the Wright–Fisher model with several classes of mutations

One generation of three genes, from a population carrying one allele of class `0`: genes `0`
and `2` keep the allele of their parents and gene `1` mutates to a new allele of class `1`.
The probabilities of one gene with two genes in the population. The hypotheses of Strahov's
Theorem 1.1 are satisfiable: for `θ_l > 0`, the populations of `2N` genes with mutation
probabilities `θ_l / (4N)` have stationary laws for all large `N`, and the uniform sample of `n`
genes without replacement is a probability measure once `2N ≥ n`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter

namespace DomainsTest.Biology.PopulationGenetics.MultiClassWrightFisher

open Domains.Biology.PopulationGenetics.MultiClassWrightFisher

/-- A population of three genes carrying one allele (labelled by gene `0`) of class `0`. -/
def monomorphic : Fin 3 → Fin 3 × Fin 2 := fun _ => (0, 0)

/-- Gene `0` has parent `0`, gene `1` has parent `2` and mutates to a new allele of class `1`,
gene `2` has parent `1`. -/
def oneGeneration : Fin 3 → Fin 3 × Option (Fin 2) := ![(0, none), (2, some 1), (1, none)]

/-- Genes `0` and `2` keep the allele of class `0`, labelled by gene `0`; gene `1` carries a new
allele of class `1`, labelled by gene `1`. -/
example : offspring monomorphic oneGeneration = ![(0, 0), (1, 1), (0, 0)] := by
  decide

/-- If gene `1` keeps its parent's allele too, the three genes carry one allele. -/
example : offspring monomorphic ![(0, none), (2, none), (1, none)] = ![(0, 0), (0, 0), (0, 0)] := by
  decide

/-- Two mutants carry two different new alleles, even of the same class. -/
example : offspring monomorphic ![(0, some 1), (0, some 1), (0, none)] =
    ![(0, 1), (1, 1), (2, 0)] := by
  decide

/-- In a population of two genes with mutation probabilities `μ_0 = 1/10`, `μ_1 = 1/5`, a gene
has the parent `1` and keeps its allele with probability `(1 - 3/10) / 2`. -/
example : geneProb 2 ![1 / 10, 1 / 5] ((1 : Fin 2), none) = 7 / 20 := by
  simp [geneProb, Fin.sum_univ_two]
  norm_num

/-- **The hypotheses of Strahov's Theorem 1.1 are satisfiable**: for `θ_l > 0`, there are
probability measures `ν N` invariant under the Wright–Fisher kernel of `2N` genes with mutation
probabilities `θ_l / (4N)`, for all large `N`. -/
theorem exists_stationary_laws {k : ℕ} [NeZero k] (θ : Fin k → ℝ) (hθ : ∀ l, 0 < θ l) :
    ∃ ν : (N : ℕ) → Measure (Fin (2 * N) → Fin (2 * N) × Fin k),
      ∀ᶠ N in atTop, IsProbabilityMeasure (ν N) ∧
        (wrightFisherKernel (2 * N) fun l => θ l / (4 * N)).Invariant (ν N) := by
  classical
  have hex : ∀ N : ℕ, 1 ≤ N → ∑ l, θ l ≤ 4 * N →
      ∃ π : Measure (Fin (2 * N) → Fin (2 * N) × Fin k), IsProbabilityMeasure π ∧
        (wrightFisherKernel (2 * N) fun l => θ l / (4 * N)).Invariant π := by
    intro N hN hθN
    have : NeZero (2 * N) := ⟨by omega⟩
    have hN' : (0 : ℝ) < 4 * N := by positivity
    refine exists_invariant_wrightFisherKernel (fun l => div_nonneg (hθ l).le hN'.le) ?_
    rw [← sum_div, div_le_one hN']
    exact hθN
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (∑ l, θ l)
  refine ⟨fun N => if h : 1 ≤ N ∧ ∑ l, θ l ≤ 4 * N then (hex N h.1 h.2).choose else 0, ?_⟩
  filter_upwards [eventually_ge_atTop (N₀ + 1)] with N hN
  have h1 : 1 ≤ N := by omega
  have h2 : ∑ l, θ l ≤ 4 * N := by
    have : (N₀ : ℝ) ≤ N := by exact_mod_cast (by omega : N₀ ≤ N)
    linarith
  simp only [h1, h2, and_self, dite_true]
  exact (hex N h1 h2).choose_spec

/-- A sample of `n` genes drawn without replacement from a population of `M` genes is uniform on
the injective maps `Fin n → Fin M`; its law is a probability measure for `n ≤ M`. -/
theorem isProbabilityMeasure_uniformOn_injective {M n : ℕ} (hn : n ≤ M) :
    IsProbabilityMeasure (uniformOn {s : Fin n → Fin M | Function.Injective s}) :=
  isProbabilityMeasure_uniformOn (Set.toFinite _)
    ⟨Fin.castLE hn, Fin.castLE_injective hn⟩

/-- In particular the sample of `n` genes from a population of `2N` genes has a probability law
once `n ≤ 2N`. -/
example (n N : ℕ) (h : n ≤ 2 * N) :
    IsProbabilityMeasure (uniformOn {s : Fin n → Fin (2 * N) | Function.Injective s}) :=
  isProbabilityMeasure_uniformOn_injective h

end DomainsTest.Biology.PopulationGenetics.MultiClassWrightFisher
