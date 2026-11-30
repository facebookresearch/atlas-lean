/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.AffineCongestionGame
public import MathlibExt.GameTheory.PriceOfAnarchy

import Mathlib.Tactic

open Finset MathlibExt.GameTheory.PriceOfAnarchy MathlibExt.GameTheory.PotentialGame
  MathlibExt.GameTheory.NoRegretDynamics

/-! ## The two-link congestion game of AGTA Lecture 12

University of Edinburgh, *Algorithmic Game Theory and its Applications*, Lecture 12,
"Inefficiency of Equilibria" (2025), "Back to congestion games". Two players each choose one of
two parallel links. Link `0` costs each of its `k` users `k` and
link `1` costs `2`. Both players on link `0` is a pure Nash equilibrium of social cost `4`, and
the two split profiles are optimal pure Nash equilibria of social cost `3`: the pure price of
anarchy is `4 / 3` and the pure price of stability is `1`. -/

/-- The two-link game: link `0` costs `k` to each of its `k` users, link `1` costs `2`. -/
private noncomputable def pigou : CongestionGame (Fin 2) (Fin 2) (fun _ => Fin 2) where
  uses _ r := {r}
  delay e k := if e = 0 then k else 2

private theorem fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

private theorem load_pigou (s : Fin 2 → Fin 2) (e : Fin 2) :
    (pigou.load s e : ℝ) = (if e = s 0 then 1 else 0) + (if e = s 1 then 1 else 0) := by
  simp only [CongestionGame.load, pigou, mem_singleton, Finset.card_filter, Fin.sum_univ_two,
    Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private theorem cost_pigou (i : Fin 2) (s : Fin 2 → Fin 2) :
    pigou.cost i s = if s i = 0 then (pigou.load s 0 : ℝ) else 2 := by
  change (∑ e ∈ ({s i} : Finset (Fin 2)), pigou.delay e (pigou.load s e)) = _
  rw [sum_singleton]
  by_cases h : s i = 0 <;> simp [pigou, h]

private theorem socialCost_pigou (s : Fin 2 → Fin 2) :
    socialCost pigou.cost s = if s 0 = s 1 then 4 else 3 := by
  simp only [socialCost, Fin.sum_univ_two, cost_pigou, load_pigou]
  rcases fin_two_cases (s 0) with h0 | h0 <;> rcases fin_two_cases (s 1) with h1 | h1 <;>
    simp [h0, h1] <;> norm_num

private theorem optCost_pigou : optCost pigou.cost = 3 := by
  refine (isLeast_optCost pigou.cost).unique ⟨⟨![0, 1], ?_⟩, ?_⟩
  · rw [socialCost_pigou]
    simp
  · rintro _ ⟨s, rfl⟩
    rw [socialCost_pigou]
    split_ifs <;> norm_num

private theorem isPureNash_pigou_iff (s : Fin 2 → Fin 2) :
    IsPureNash pigou.cost s ↔ ¬ (s 0 = 1 ∧ s 1 = 1) := by
  unfold IsPureNash
  simp only [Fin.forall_fin_two, cost_pigou, load_pigou, Function.update_apply]
  rcases fin_two_cases (s 0) with h0 | h0 <;> rcases fin_two_cases (s 1) with h1 | h1 <;>
    simp [h0, h1] <;> norm_num

private theorem socialCost_pigou_le (s : Fin 2 → Fin 2) : socialCost pigou.cost s ≤ 4 := by
  rw [socialCost_pigou]
  split_ifs <;> norm_num

/-- **The pure price of anarchy of the two-link game is `4 / 3`** (AGTA Lecture 12): the worst
pure Nash equilibrium costs `4` and the optimum is `3`. -/
private theorem isPriceOfAnarchy_pigou_pure :
    IsPriceOfAnarchy pigou.cost (pureNashEquilibria pigou.cost) (4 / 3) := by
  refine ⟨(fun μ hμ => by
    obtain ⟨t, -, rfl⟩ := hμ
    refine ⟨fun u => by by_cases hu : u = t <;> simp [hu], ?_⟩
    simp), by rw [optCost_pigou]; norm_num, ?_⟩
  rw [image_pureNashEquilibria, optCost_pigou, show (4 / 3 : ℝ) * 3 = 4 by norm_num]
  refine ⟨?_, fun x hx => ?_⟩
  · rintro _ ⟨s, -, rfl⟩
    exact socialCost_pigou_le s
  · have h4 := hx ⟨![0, 0], (isPureNash_pigou_iff _).2 (by simp), rfl⟩
    simpa [socialCost_pigou] using h4

/-- **The pure price of stability of the two-link game is `1`**: the optimal split profile is a
pure Nash equilibrium. -/
example : IsPriceOfStability pigou.cost (pureNashEquilibria pigou.cost) 1 := by
  refine ⟨(fun μ hμ => by
    obtain ⟨t, -, rfl⟩ := hμ
    refine ⟨fun u => by by_cases hu : u = t <;> simp [hu], ?_⟩
    simp), by rw [optCost_pigou]; norm_num, ?_⟩
  rw [image_pureNashEquilibria, optCost_pigou, one_mul]
  refine ⟨?_, fun x hx => ?_⟩
  · rintro _ ⟨s, -, rfl⟩
    rw [socialCost_pigou]
    split_ifs <;> norm_num
  · have h3 := hx ⟨![0, 1], (isPureNash_pigou_iff _).2 (by simp), rfl⟩
    simpa [socialCost_pigou] using h3

/-- The coarse correlated price of anarchy of the two-link game is `4 / 3` as well: no profile
costs more than `4`, and the pure equilibrium of cost `4` is a coarse correlated
equilibrium. -/
private theorem isPriceOfAnarchy_pigou_coarse :
    IsPriceOfAnarchy pigou.cost (coarseCorrelatedEquilibria pigou.cost) (4 / 3) := by
  refine ⟨fun μ hμ => isDistribution_of_mem_coarseCorrelatedEquilibria hμ,
    by rw [optCost_pigou]; norm_num, ?_⟩
  rw [optCost_pigou, show (4 / 3 : ℝ) * 3 = 4 by norm_num]
  have hsub := (correlatedEquilibria_subset_coarseCorrelatedEquilibria pigou.cost).trans'
    ((mixedNashEquilibria_subset_correlatedEquilibria pigou.cost).trans'
      (pureNashEquilibria_subset_mixedNashEquilibria pigou.cost))
  refine ⟨?_, fun x hx => ?_⟩
  · rintro _ ⟨μ, hμ, rfl⟩
    have hd := isDistribution_of_mem_coarseCorrelatedEquilibria hμ
    calc ∑ s, μ s * socialCost pigou.cost s ≤ ∑ s, μ s * 4 :=
          sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (socialCost_pigou_le s) (hd.1 s)
      _ = 4 := by rw [← sum_mul, hd.2, one_mul]
  · have hmem : (fun t => if t = ![0, 0] then (1 : ℝ) else 0) ∈
        coarseCorrelatedEquilibria pigou.cost :=
      hsub ⟨![0, 0], (isPureNash_pigou_iff _).2 (by simp), rfl⟩
    have h4 := hx ⟨_, hmem, rfl⟩
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte] at h4
    simpa [socialCost_pigou] using h4

/-- The chain of `exists_isPriceOfAnarchy_chain` collapses for the two-link game: its ends are
both `4 / 3`, so the mixed and correlated prices of anarchy are `4 / 3` too. -/
example : ∃ ρm ρc : ℝ, IsPriceOfAnarchy pigou.cost (mixedNashEquilibria pigou.cost) ρm ∧
    IsPriceOfAnarchy pigou.cost (correlatedEquilibria pigou.cost) ρc ∧ ρm = 4 / 3 ∧
      ρc = 4 / 3 := by
  obtain ⟨ρp, ρm, ρc, ρcc, hp, hm, hc, hcc, -, h1, h2, h3⟩ :=
    exists_isPriceOfAnarchy_chain (by rw [optCost_pigou]; norm_num)
      ⟨![0, 0], (isPureNash_pigou_iff _).2 (by simp)⟩
  have ep := hp.unique isPriceOfAnarchy_pigou_pure
  have ecc := hcc.unique isPriceOfAnarchy_pigou_coarse
  exact ⟨ρm, ρc, hm, hc, by linarith, by linarith⟩

/-- The robust chain theorem applies to the two-link game, whose delays are affine and hence
`(5/3, 1/3)`-smooth: every price of anarchy in the chain is at most `5 / 2`. -/
example : ∃ ρp ρm ρc ρcc : ℝ, IsPriceOfAnarchy pigou.cost (pureNashEquilibria pigou.cost) ρp ∧
    IsPriceOfAnarchy pigou.cost (mixedNashEquilibria pigou.cost) ρm ∧
    IsPriceOfAnarchy pigou.cost (correlatedEquilibria pigou.cost) ρc ∧
    IsPriceOfAnarchy pigou.cost (coarseCorrelatedEquilibria pigou.cost) ρcc ∧
    1 ≤ ρp ∧ ρp ≤ ρm ∧ ρm ≤ ρc ∧ ρc ≤ ρcc ∧ ρcc ≤ 5 / 3 / (1 - 1 / 3) := by
  have hsm : IsSmooth pigou.cost (5 / 3) (1 / 3) :=
    MathlibExt.GameTheory.AffineCongestionGame.isSmooth_of_affine pigou (a := ![1, 0])
      (b := ![0, 2]) (fun e => by fin_cases e <;> simp) (fun e => by fin_cases e <;> simp)
      fun e n => by fin_cases e <;> simp [pigou]
  exact hsm.exists_isPriceOfAnarchy_chain_le (by norm_num) (by rw [optCost_pigou]; norm_num)
    ⟨![0, 0], (isPureNash_pigou_iff _).2 (by simp)⟩

/-! ## Undefined measures are not junk values -/

/-- Matching pennies in cost form: player `0` pays `1` when the coins match and `3` otherwise,
player `1` the reverse. Every profile has social cost `4`, and none is a pure Nash
equilibrium. -/
private def pennies (i : Fin 2) (s : Fin 2 → Bool) : ℝ :=
  if i = 0 then (if s 0 = s 1 then 1 else 3) else (if s 0 = s 1 then 3 else 1)

private theorem socialCost_pennies (s : Fin 2 → Bool) : socialCost pennies s = 4 := by
  simp only [socialCost, Fin.sum_univ_two, pennies]
  simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Fin.isValue, ↓reduceIte]
  split_ifs <;> norm_num

private theorem not_isPureNash_pennies (s : Fin 2 → Bool) : ¬ IsPureNash pennies s := by
  intro h
  have h0 := h 0 (!s 0)
  have h1 := h 1 (!s 1)
  simp only [pennies, Function.update_apply] at h0 h1
  cases hs0 : s 0 <;> cases hs1 : s 1 <;> simp [hs0, hs1] at h0 h1

/-- Without pure Nash equilibria the pure price of anarchy is undefined, not `0`. -/
example (ρ : ℝ) : ¬ IsPriceOfAnarchy pennies (pureNashEquilibria pennies) ρ := by
  intro h
  obtain ⟨s, hs⟩ := (pureNashEquilibria_nonempty_iff pennies).1 h.nonempty
  exact not_isPureNash_pennies s hs

/-- The mixed price of anarchy of matching pennies exists by Nash's theorem, and it is `1`: every
outcome costs `4`. -/
example : IsPriceOfAnarchy pennies (mixedNashEquilibria pennies) 1 := by
  have hopt : optCost pennies = 4 := by
    simp [optCost, socialCost_pennies]
  have himg : (fun μ => ∑ s, μ s * socialCost pennies s) '' mixedNashEquilibria pennies =
      {4} := by
    refine (Set.Nonempty.image _ (mixedNashEquilibria_nonempty pennies)).subset_singleton_iff.1
      ?_
    rintro _ ⟨μ, hμ, rfl⟩
    have hd := isDistribution_of_mem_coarseCorrelatedEquilibria
      (correlatedEquilibria_subset_coarseCorrelatedEquilibria pennies
        (mixedNashEquilibria_subset_correlatedEquilibria pennies hμ))
    simp only [socialCost_pennies, ← sum_mul, hd.2, one_mul, Set.mem_singleton_iff]
  refine ⟨fun μ hμ => isDistribution_of_mem_coarseCorrelatedEquilibria
      (correlatedEquilibria_subset_coarseCorrelatedEquilibria pennies
        (mixedNashEquilibria_subset_correlatedEquilibria pennies hμ)),
    by rw [hopt]; norm_num, ?_⟩
  rw [himg, hopt, one_mul]
  exact isLUB_singleton

/-- When `OPT = 0` no price of anarchy is defined, for any class: nothing is divided by zero. -/
example (E : Set ((Fin 2 → Bool) → ℝ)) (ρ : ℝ) :
    ¬ IsPriceOfAnarchy (fun (_ : Fin 2) (_ : Fin 2 → Bool) => (0 : ℝ)) E ρ := by
  rintro ⟨-, hopt, -⟩
  simp [optCost, socialCost] at hopt

/-- A class whose members are not distributions has no price: for the class `{0}` (the zero
weight function) with one player, one strategy and cost `1`, neither measure is defined, even
though `OPT = 1 > 0`. -/
example (ρ : ℝ) :
    ¬ IsPriceOfAnarchy (fun (_ : Fin 1) (_ : Fin 1 → Fin 1) => (1 : ℝ)) {0} ρ ∧
      ¬ IsPriceOfStability (fun (_ : Fin 1) (_ : Fin 1 → Fin 1) => (1 : ℝ)) {0} ρ := by
  constructor
  · rintro ⟨hdist, -, -⟩
    have hz := hdist 0 (Set.mem_singleton 0)
    simp [MathlibExt.GameTheory.NoRegretDynamics.IsDistribution] at hz
  · rintro ⟨hdist, -, -⟩
    have hz := hdist 0 (Set.mem_singleton 0)
    simp [MathlibExt.GameTheory.NoRegretDynamics.IsDistribution] at hz

#print axioms exists_isPriceOfAnarchy
#print axioms IsPriceOfAnarchy.nonempty
#print axioms IsPriceOfAnarchy.unique
#print axioms IsPriceOfAnarchy.le_iff
#print axioms IsPriceOfAnarchy.one_le
#print axioms IsPriceOfAnarchy.mono
#print axioms exists_isPriceOfStability
#print axioms IsPriceOfStability.le_isPriceOfAnarchy
#print axioms pureNashEquilibria_subset_mixedNashEquilibria
#print axioms mixedNashEquilibria_subset_correlatedEquilibria
#print axioms correlatedEquilibria_subset_coarseCorrelatedEquilibria
#print axioms IsSmooth.socialCost_le_of_isPureNash
#print axioms IsSmooth.isPriceOfAnarchy_le
/-- A class whose members are not distributions has no price: for the class `{0}` (the zero
weight function) with one player, one strategy and cost `1`, neither measure is defined, even
though `OPT = 1 > 0`. -/
example (ρ : ℝ) :
    ¬ IsPriceOfAnarchy (fun (_ : Fin 1) (_ : Fin 1 → Fin 1) => (1 : ℝ)) {0} ρ ∧
      ¬ IsPriceOfStability (fun (_ : Fin 1) (_ : Fin 1 → Fin 1) => (1 : ℝ)) {0} ρ := by
  constructor
  · rintro ⟨hdist, -, -⟩
    have hz := hdist 0 (Set.mem_singleton 0)
    simp [MathlibExt.GameTheory.NoRegretDynamics.IsDistribution] at hz
  · rintro ⟨hdist, -, -⟩
    have hz := hdist 0 (Set.mem_singleton 0)
    simp [MathlibExt.GameTheory.NoRegretDynamics.IsDistribution] at hz

#print axioms exists_isPriceOfAnarchy_chain
/-- A class whose members are not distributions has no price: for the class `{0}` (the zero
weight function) with one player, one strategy and cost `1`, neither measure is defined, even
though `OPT = 1 > 0`. -/
example (ρ : ℝ) :
    ¬ IsPriceOfAnarchy (fun (_ : Fin 1) (_ : Fin 1 → Fin 1) => (1 : ℝ)) {0} ρ ∧
      ¬ IsPriceOfStability (fun (_ : Fin 1) (_ : Fin 1 → Fin 1) => (1 : ℝ)) {0} ρ := by
  constructor
  · rintro ⟨hdist, -, -⟩
    have hz := hdist 0 (Set.mem_singleton 0)
    simp [MathlibExt.GameTheory.NoRegretDynamics.IsDistribution] at hz
  · rintro ⟨hdist, -, -⟩
    have hz := hdist 0 (Set.mem_singleton 0)
    simp [MathlibExt.GameTheory.NoRegretDynamics.IsDistribution] at hz

#print axioms exists_isPriceOfAnarchy_mixed_chain
#print axioms IsSmooth.exists_isPriceOfAnarchy_chain_le
