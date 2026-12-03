/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTreeCost
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for ordered coalescences in dated trees

The expected probabilities are obtained from the continuous-time integral and uniform root
pairs; none of the deferred theorems are imported.
-/

namespace DomainsTest.Biology.RankedGeneTree

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Domains.Biology.RankedGeneTree Finset

private def pair {n : ℕ} (a b : Fin n) (h : a ≠ b) : LineagePair n := ⟨{a, b}, card_pair h⟩

private def ab : RankedHistory 3
  | ⟨0, _⟩ => pair (n := 3) 0 1 (by decide)
  | ⟨1, _⟩ => pair (n := 2) 0 1 (by decide)

private def ac : RankedHistory 3
  | ⟨0, _⟩ => pair (n := 3) 0 2 (by decide)
  | ⟨1, _⟩ => pair (n := 2) 0 1 (by decide)

private def dated (G : RankedHistory 3) (t : ℝ) (ht : 0 < t) : DatedTree 3 where
  history := G
  age i := if i.val = 0 then 1 else 1 + t
  increasing := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  nonneg := by intro i; split <;> linarith

private example (t : ℝ) (ht : 0 < t) :
    (dated ab t ht).toSpeciesTree (by decide) = triple t := by
  change SpeciesTree.node (.node (.leaf 0) (.leaf 1) ((1 + t) - 1)) (.leaf 2) 0 = _
  simp [triple]

private def pops := blocksAfter ab 1

example : topology ab ≠ topology ac ∧ topology ab = tripleTree {0, 1} := by decide +kernel

example : minimumLineages (dated ab 1 one_pos) ab 1 = 2 ∧
    minimumLineages (dated ab 1 one_pos) ac 1 = 3 := by decide +kernel

private theorem lone_pair (t : ℝ) : intervalMass pops ab 0 1 t = 1 - Real.exp (-t) := by
  have f : fits pops ab 1 = true := by decide +kernel
  have r₀ : totalRate pops ab 0 = 1 := by decide +kernel
  have r₁ : totalRate pops ab 1 = 0 := by decide +kernel
  simp only [intervalMass, show 0 < 3 - 1 by decide, f, and_self, ite_true, r₀, r₁,
    Nat.cast_one, Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one, neg_one_mul]
  rw [intervalIntegral.integral_comp_neg Real.exp, integral_exp]
  simp

private theorem ranked_triple (S G : RankedHistory 3) (t : ℝ) (ht : 0 < t) :
    rankedProbability (dated S t ht) G =
      intervalMass (blocksAfter S 1) G 0 0 t / 3 + intervalMass (blocksAfter S 1) G 0 1 t +
      intervalMass (blocksAfter S 1) G 0 2 t := by
  have e : (List.finRange (3 - 2)).map (epoch (dated S t ht)) = [(blocksAfter S 1, t)] := by
    change [(blocksAfter S 1, (1 + t) - 1)] = _
    simp
  have r₀ : rootSuffix 3 0 = (3 : ℝ)⁻¹ := by norm_num [rootSuffix, show Icc 2 3 = {2, 3} by decide]
  have r₁ : rootSuffix 3 1 = 1 := by norm_num [rootSuffix]
  have r₂ : rootSuffix 3 2 = 1 := by norm_num [rootSuffix]
  rw [rankedProbability, e]
  simp only [pathSum, Nat.sub_zero, sum_range_succ, sum_range_zero, Nat.zero_add, r₀, r₁, r₂]
  ring

private theorem zeros (P : List (Finset (Fin 3))) (G : RankedHistory 3)
    (hf : fits P G 2 = false) (t : ℝ) : intervalMass P G 0 2 t = 0 := by
  simp [intervalMass, hf]

private theorem match_prob {t : ℝ} (ht : 0 < t) :
    rankedProbability (dated ab t ht) ab = 1 - (2 / 3) * Real.exp (-t) := by
  rw [ranked_triple, zeros _ _ (by decide +kernel), ← show pops = blocksAfter ab 1 from rfl,
    lone_pair, intervalMass_noJump, show totalRate pops ab 0 = 1 by decide +kernel]
  push_cast
  rw [neg_one_mul]
  ring

private theorem discord_prob (S G : RankedHistory 3) {t : ℝ} (ht : 0 < t)
    (hf : fits (blocksAfter S 1) G 1 = false) (hr : totalRate (blocksAfter S 1) G 0 = 1) :
    rankedProbability (dated S t ht) G = Real.exp (-t) / 3 := by
  rw [ranked_triple]
  simp [intervalMass, hf, hr]

/-- Positive length `log 2`: exchanging the species cherry, while keeping the *same*
ranked gene tree, changes the probability from `2/3` to `1/6`. An unconditioned survival
factor, equiprobable-topologies rule or missing root divisor fails this check. -/
private theorem positive_triples :
    rankedProbability (dated ab (Real.log 2) (Real.log_pos (by norm_num))) ab = 2 / 3 ∧
    rankedProbability (dated ac (Real.log 2) (Real.log_pos (by norm_num))) ab = 1 / 6 := by
  rw [match_prob, discord_prob ac ab _ (by decide +kernel) (by decide +kernel),
    Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- The same three-leaf example evaluated by the spectral *forward table*, including
its lower bounds and root denominator; compare `positive_triples`, proved by integration. -/
private theorem table_triples :
    let S := dated ab (Real.log 2) (Real.log_pos (by norm_num))
    tableProbability S ab = 2 / 3 ∧ tableProbability S ac = 1 / 6 := by
  dsimp only
  let S := dated ab (Real.log 2) (Real.log_pos (by norm_num))
  change tableProbability S ab = _ ∧ tableProbability S ac = _
  have ep : epoch S (0 : Fin (3 - 2)) = (pops, Real.log 2) := by
    change (_, 1 + Real.log 2 - 1) = _
    simp
    rfl
  have h₀ : minimumLineages S ab 0 = 3 := by decide +kernel
  have h₁ : minimumLineages S ab 1 = 2 := by decide +kernel
  have k₀ : minimumLineages S ac 0 = 3 := by decide +kernel
  have k₁ : minimumLineages S ac 1 = 3 := by decide +kernel
  have rt : (totalRate pops ab 0 = 1 ∧ totalRate pops ab 1 = 0) ∧ totalRate pops ac 0 = 1 := by
    decide +kernel
  have E : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
  simp only [tableProbability, forwardRow, show 3 - 2 = 1 by decide, h₀, h₁, k₀, k₁,
    show List.finRange (3 - 2) = [0] by decide, List.take_succ_cons, List.take_zero,
    List.foldl_cons, List.foldl_nil, Fin.val_zero, Nat.zero_add, ep,
    show Icc 2 3 = {2, 3} by decide, Icc_self, sum_singleton,
    sum_insert (by decide : 2 ∉ ({3} : Finset ℕ))]
  have c₃ : Fintype.card (RankedHistory 3) = 3 := by decide +kernel
  have c₂ : Fintype.card (RankedHistory 2) = 1 := by decide +kernel
  norm_num [c₂, c₃, spectral, h₀, h₁, k₀, k₁, show range 2 = {0, 1} by decide,
    show ({0, 1} : Finset ℕ).erase 1 = {0} by decide, rt.1.1, rt.1.2, rt.2, E]

/-- The independently defined branch-length tree and unranked MSC agree on the matching
triple, which has just one possible ranking. -/
example {t : ℝ} (ht : 0 < t) :
    rankedProbability (dated ab t ht) ab = geneTreeProb (triple t) (· = tripleTree {0, 1}) := by
  rw [match_prob, geneTreeProb_triple_matching]

/-- Two rankings of a balanced four-leaf topology: merge the two cherries in opposite
orders. They are different prescribed histories with the same unranked clades. -/
private def leftFirst : RankedHistory 4
  | ⟨0, _⟩ => pair (n := 4) 0 1 (by decide)
  | ⟨1, _⟩ => pair (n := 3) 1 2 (by decide)
  | ⟨2, _⟩ => pair (n := 2) 0 1 (by decide)

private def rightFirst : RankedHistory 4
  | ⟨0, _⟩ => pair (n := 4) 2 3 (by decide)
  | ⟨1, _⟩ => pair (n := 3) 0 1 (by decide)
  | ⟨2, _⟩ => pair (n := 2) 0 1 (by decide)

example : topology leftFirst = topology rightFirst ∧
    rankings 4 (topology leftFirst) = {leftFirst, rightFirst} ∧ leftFirst ≠ rightFirst := by
  decide +kernel

/-- Both pairs become available, one in each population. The two prescribed mergers have
rates `2,1,0` along their path. At duration `log 2` the spectral weight of *one* order is
`1/8`, not the probability `1/4` that both cherries form in either order. -/
private theorem two_cherries :
    spectral (blocksAfter leftFirst 2) rightFirst 0 2 (Real.log 2) = 1 / 8 := by
  let P := blocksAfter leftFirst 2
  change spectral P rightFirst 0 2 _ = _
  have h₀ : totalRate P rightFirst 0 = 2 := by decide +kernel
  have h₁ : totalRate P rightFirst 1 = 1 := by decide +kernel
  have h₂ : totalRate P rightFirst 2 = 0 := by decide +kernel
  have E : Real.exp (-(2 * Real.log 2)) = (1 / 2 : ℝ) ^ 2 := by
    rw [show -(2 * Real.log 2) = -(Real.log 2 + Real.log 2) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num)]
    norm_num
  have F : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
  simp only [spectral, Nat.zero_add, show range (2 + 1) = {0, 1, 2} by decide]
  norm_num [show ({0, 1, 2} : Finset ℕ).erase 1 = {0, 2} by decide,
    show ({0, 1, 2} : Finset ℕ).erase 2 = {0, 1} by decide, h₀, h₁, h₂, E, F,
    Finset.prod_insert, Finset.sum_insert]

/-- At zero elapsed time, survival is certain and even the first eligible pair cannot have
merged. At an incompatible positive-length boundary its transition is also zero. -/
example : intervalMass pops ab 0 0 0 = 1 ∧ intervalMass pops ab 0 1 0 = 0 ∧
    intervalMass pops ac 0 1 1 = 0 := by
  have hf : fits pops ac 1 = false := by decide +kernel
  simp [intervalMass, hf]

/-- One arithmetic step is not a complete run: the halt also costs a step. Exponentiating
an input word produces its actual exponential, not a preloaded probability. -/
example (x : ℝ) :
    Cost.run [.exp 0 1, .halt] 1 0 (fun _ => x) = none ∧
    (Cost.run [.exp 0 1, .halt] 2 0 (fun _ => x)).map (fun mem => mem 0) = some (Real.exp x) := by
  simp [Cost.run]

/-- The raw input stores both ages and the sample size, with no precomputed probabilities. -/
public theorem arithmetic_inputs {t : ℝ} (ht : 0 < t) :
    ∃ (S : DatedTree 3) (G : RankedHistory 3), Cost.input S G 0 = 3 ∧ Cost.input S G 5 = 1 ∧
      Cost.input S G 10 = 1 + t ∧ Cost.input S G 11 = 0 := by
  exact ⟨dated ab t ht, ac, rfl, rfl, rfl, rfl⟩

end DomainsTest.Biology.RankedGeneTree
