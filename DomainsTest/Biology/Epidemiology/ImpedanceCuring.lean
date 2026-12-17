/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.ImpedanceCuring
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Tests for `Domains.Biology.Epidemiology.ImpedanceCuring`

The fixtures are the path `0 - 1 - 2 - 3` with unit weights as a contact network `pathN`, with the
demographic groups `{0, 1}` and `{2, 3}` (`grp`), a one-node network `loopN` with a self-loop, and
a one-edge network `edgeN`. The tests check the fields of `ContactNetwork`, the degrees `degree`
(a self-loop counts) and the maximum degree `maxDegree`, the infection rates `infectionRate`,
curing allocations `IsCuringAllocation` (positive cases, one strictly within the budget, and
negative cases), cuts of `pathN`, the `γ`-fair crusades `IsFairCrusade` (fair and unfair crusades
with one checkpoint and with two, a case that needs the `+ 1` slack, invalid checkpoint lists), the
fair impedance `fairImpedance` (`⊤` when no crusade is fair, and values where it is the least
width of a crusade and exceeds the cut), and instances of some of the theorems.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.ImpedanceCuring

open Domains.Biology.Epidemiology.ImpedanceCuring MathlibExt.Combinatorics.Graph.Impedance
open Finset

/-- The weights of the path `0 - 1 - 2 - 3`. -/
def pathW : Fin 4 → Fin 4 → ℝ := ![![0, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 0]]

/-- The path `0 - 1 - 2 - 3` as a contact network. -/
def pathN : ContactNetwork (Fin 4) where
  w := pathW
  symm u v := by fin_cases u <;> fin_cases v <;> simp [pathW]
  nonneg u v := by fin_cases u <;> fin_cases v <;> simp [pathW]
  le_one u v := by fin_cases u <;> fin_cases v <;> simp [pathW]

/-- The demographic groups `{0, 1}` (group `0`) and `{2, 3}` (group `1`). -/
def grp : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- A network on one node with a self-loop of weight `1`. -/
def loopN : ContactNetwork (Fin 1) where
  w _ _ := 1
  symm _ _ := rfl
  nonneg _ _ := zero_le_one
  le_one _ _ := le_rfl

/-! ### The model -/

example (N : ContactNetwork (Fin 2)) : N.w 0 1 = N.w 1 0 := N.symm 0 1
example (N : ContactNetwork (Fin 2)) : 0 ≤ N.w 0 1 := N.nonneg 0 1
example (N : ContactNetwork (Fin 2)) : N.w 0 1 ≤ 1 := N.le_one 0 1

/-! ### Degrees, infection rates and allocations -/

-- the degree `∑_v w u v` includes the weight of a self-loop
example : loopN.degree 0 = 1 := by simp [ContactNetwork.degree, loopN]

example : pathN.degree 0 = 1 := by simp [ContactNetwork.degree, pathN, pathW, Fin.sum_univ_four]
example : pathN.degree 1 = 2 := by
  simp [ContactNetwork.degree, pathN, pathW, Fin.sum_univ_four]; norm_num

theorem degree_le_two (u : Fin 4) : pathN.degree u ≤ 2 := by
  fin_cases u <;> simp [ContactNetwork.degree, pathN, pathW, Fin.sum_univ_four] <;> norm_num

example : pathN.maxDegree = 2 := by
  refine le_antisymm (sup'_le _ _ fun u _ => degree_le_two u) ?_
  have h : pathN.degree 1 = 2 := by
    simp [ContactNetwork.degree, pathN, pathW, Fin.sum_univ_four]; norm_num
  exact h ▸ pathN.degree_le_maxDegree 1

-- the rate counts the infected neighbours of `v`, not those of the infected nodes
example : pathN.infectionRate {0, 2} 1 = 2 := by
  simp [ContactNetwork.infectionRate, pathN, pathW]; norm_num
example : pathN.infectionRate {0} 3 = 0 := by simp [ContactNetwork.infectionRate, pathN, pathW]
example : pathN.infectionRate ∅ 1 = 0 := by simp [ContactNetwork.infectionRate]

example : ContactNetwork.IsCuringAllocation (1 : ℝ) (![1, 0, 0, 0] : Fin 4 → ℝ) :=
  ⟨fun u => by fin_cases u <;> simp, by simp [Fin.sum_univ_four]⟩
example : ContactNetwork.IsCuringAllocation (1 : ℝ) (![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) :=
  ⟨fun u => by fin_cases u <;> norm_num, by norm_num [Fin.sum_univ_four]⟩
-- strictly within the budget
example : ContactNetwork.IsCuringAllocation (1 : ℝ) (![1 / 2, 0, 0, 0] : Fin 4 → ℝ) :=
  ⟨fun u => by fin_cases u <;> norm_num, by norm_num [Fin.sum_univ_four]⟩
-- over the budget
example : ¬ ContactNetwork.IsCuringAllocation (1 : ℝ) (![1, 1, 0, 0] : Fin 4 → ℝ) := by
  rintro ⟨-, h⟩
  norm_num [Fin.sum_univ_four] at h
-- a negative rate
example : ¬ ContactNetwork.IsCuringAllocation (1 : ℝ) (![-1, 1, 0, 0] : Fin 4 → ℝ) := by
  rintro ⟨h, -⟩
  have := h 0
  norm_num at this

/-! ### Cuts -/

theorem compl_03 : ({0, 3} : Finset (Fin 4))ᶜ = {1, 2} := by decide

example : cut pathN.w {0, 3} = 2 := by
  rw [cut, compl_03]
  simp [pathN, pathW]; norm_num

example : ∑ v ∈ ({0, 3} : Finset (Fin 4))ᶜ, pathN.infectionRate {0, 3} v = cut pathN.w {0, 3} :=
  pathN.sum_infectionRate_eq_cut _

example : cut pathN.w ({0} ∪ {3}) ≤ cut pathN.w {0} + pathN.maxDegree * ({3} : Finset _).card :=
  pathN.cut_union_le_maxDegree _ _

example : cut pathN.w ({0} ∪ {3}) ≤ cut pathN.w {0} + cut pathN.w {3} :=
  pathN.cut_union_le _ _

example : cut pathN.w {0, 3} ≤ ∑ u ∈ ({0, 3} : Finset (Fin 4)), pathN.degree u :=
  pathN.cut_le_sum_degree _

/-! ### Fair crusades -/

theorem bags_0213 : (crusadeOf ([0, 2, 1, 3] : List (Fin 4))).getD 0 ∅ \
    (crusadeOf ([0, 2, 1, 3] : List (Fin 4))).getD 2 ∅ = {0, 2} := by decide

theorem bags_0123 : (crusadeOf ([0, 1, 2, 3] : List (Fin 4))).getD 0 ∅ \
    (crusadeOf ([0, 1, 2, 3] : List (Fin 4))).getD 2 ∅ = {0, 1} := by decide

theorem head_0213 : (crusadeOf ([0, 2, 1, 3] : List (Fin 4))).headD ∅ = univ := by decide
theorem head_0123 : (crusadeOf ([0, 1, 2, 3] : List (Fin 4))).headD ∅ = univ := by decide

theorem card_grp (h : Fin 2) : ((univ : Finset (Fin 4)).filter (grp · = h)).card = 2 := by
  fin_cases h <;> decide

-- curing one node of each group before the checkpoint `2` is fair
example : IsFairCrusade grp 1 [2] (crusadeOf [0, 2, 1, 3]) := by
  refine ⟨by decide, by decide, ?_⟩
  intro ab hab h
  have hab' : ab = (0, 2) := by simpa using hab
  subst hab'
  have hc : ∀ h : Fin 2, (({0, 2} : Finset (Fin 4)).filter (grp · = h)).card = 1 := by decide
  rw [bags_0213, head_0213, card_grp, hc]
  norm_num

-- curing both nodes of group `0` first is not `1`-fair: `2 < 1 * (2 / 4) * 2 + 1` fails
example : ¬ IsFairCrusade grp 1 [2] (crusadeOf [0, 1, 2, 3]) := by
  rintro ⟨-, -, h⟩
  have := h (0, 2) (by simp) 0
  rw [bags_0123, head_0123, card_grp,
    show (({0, 1} : Finset (Fin 4)).filter (grp · = 0)).card = 2 by decide] at this
  norm_num at this

-- but it is `2`-fair: `2 < 2 * (2 / 4) * 2 + 1`
example : IsFairCrusade grp 2 [2] (crusadeOf [0, 1, 2, 3]) := by
  refine ⟨by decide, by decide, ?_⟩
  intro ab hab h
  have hab' : ab = (0, 2) := by simpa using hab
  subst hab'
  have hc : ∀ h : Fin 2, (({0, 1} : Finset (Fin 4)).filter (grp · = h)).card ≤ 2 := by decide
  rw [bags_0123, head_0123, card_grp]
  norm_num
  have := hc h
  omega

-- no checkpoints: every crusade is fair
example : IsFairCrusade grp 1 [] (crusadeOf [0, 1, 2, 3]) :=
  ⟨by decide, by simp, by simp⟩

-- checkpoints must satisfy `0 < τ₁ < ⋯ < τₛ < k`
example : ¬ IsFairCrusade grp 5 [0] (crusadeOf [0, 1, 2, 3]) := by
  rintro ⟨h, -⟩
  revert h
  decide
example : ¬ IsFairCrusade grp 5 [2, 1] (crusadeOf [0, 1, 2, 3]) := by
  rintro ⟨h, -⟩
  revert h
  decide
example : ¬ IsFairCrusade grp 5 [4] (crusadeOf [0, 1, 2, 3]) := by
  rintro ⟨-, h, -⟩
  have := h 4 (by simp)
  revert this
  decide
example : IsFairCrusade grp 5 [3] (crusadeOf [0, 1, 2, 3]) := by
  refine ⟨by decide, by decide, ?_⟩
  intro ab hab h
  have hab' : ab = (0, 3) := by simpa using hab
  subst hab'
  have hS : (crusadeOf ([0, 1, 2, 3] : List (Fin 4))).getD 0 ∅ \
      (crusadeOf ([0, 1, 2, 3] : List (Fin 4))).getD 3 ∅ = {0, 1, 2} := by decide
  have hc : ∀ h : Fin 2, (({0, 1, 2} : Finset (Fin 4)).filter (grp · = h)).card ≤ 2 := by decide
  have hc' : ((({0, 1, 2} : Finset (Fin 4)).filter (grp · = h)).card : ℝ) ≤ 2 := by
    exact_mod_cast hc h
  rw [hS, head_0123, card_grp]
  norm_num
  linarith

theorem bags_2013_01 : (crusadeOf ([2, 0, 1, 3] : List (Fin 4))).getD 0 ∅ \
    (crusadeOf ([2, 0, 1, 3] : List (Fin 4))).getD 1 ∅ = {2} := by decide

theorem bags_2013_13 : (crusadeOf ([2, 0, 1, 3] : List (Fin 4))).getD 1 ∅ \
    (crusadeOf ([2, 0, 1, 3] : List (Fin 4))).getD 3 ∅ = {0, 1} := by decide

theorem head_2013 : (crusadeOf ([2, 0, 1, 3] : List (Fin 4))).headD ∅ = univ := by decide

-- two checkpoints: the second segment `{0, 1}` is checked too, against the shares in `p₀`, so
-- curing `2` and then both nodes of group `0` is not `1`-fair: `2 < 1 * (2 / 4) * 2 + 1` fails
example : ¬ IsFairCrusade grp 1 [1, 3] (crusadeOf [2, 0, 1, 3]) := by
  rintro ⟨-, -, h⟩
  have := h (1, 3) (by simp) 0
  rw [bags_2013_13, head_2013, card_grp,
    show (({0, 1} : Finset (Fin 4)).filter (grp · = 0)).card = 2 by decide] at this
  norm_num at this

-- but it is `2`-fair: `1 < 2 * (2 / 4) * 1 + 1` on `{2}` and `2 < 2 * (2 / 4) * 2 + 1` on `{0, 1}`
example : IsFairCrusade grp 2 [1, 3] (crusadeOf [2, 0, 1, 3]) := by
  refine ⟨by decide, by decide, ?_⟩
  intro ab hab h
  have hab' : ab = (0, 1) ∨ ab = (1, 3) := by simpa using hab
  rcases hab' with rfl | rfl
  · have hc : ∀ h : Fin 2, (({2} : Finset (Fin 4)).filter (grp · = h)).card ≤ 1 := by decide
    rw [bags_2013_01, head_2013, card_grp]
    norm_num
    have := hc h
    omega
  · have hc : ∀ h : Fin 2, (({0, 1} : Finset (Fin 4)).filter (grp · = h)).card ≤ 2 := by decide
    rw [bags_2013_13, head_2013, card_grp]
    norm_num
    have := hc h
    omega

/-! ### Fair impedance -/

-- with an invalid checkpoint list no crusade is fair, and the fair impedance is `⊤`
example : fairImpedance pathN grp 1 [0] univ = ⊤ := by
  have h : fairOrderings grp 1 [0] (univ : Finset (Fin 4)) = ∅ := by
    classical
    unfold fairOrderings
    convert Finset.filter_false_of_mem (p := fun l => IsFairCrusade grp 1 [0] (crusadeOf l))
      fun l _ hf => absurd hf.1 (by decide)
  simp [fairImpedance, h]

-- one node, no checkpoints: the only crusade `[{0}, ∅]` has width `c({0}) = 1`
example : fairImpedance pathN grp 1 [] {0} = 1 := by
  have ho : orderings ({0} : Finset (Fin 4)) = {[0]} := by decide +kernel
  have h : fairOrderings grp 1 [] ({0} : Finset (Fin 4)) = {[0]} := by
    classical
    unfold fairOrderings
    rw [ho]
    convert Finset.filter_true_of_mem (p := fun l => IsFairCrusade grp 1 [] (crusadeOf l))
      fun _ _ => ⟨List.isChain_singleton _, by simp, by simp⟩
  have hc : ({0} : Finset (Fin 4))ᶜ = {1, 2, 3} := by decide
  rw [fairImpedance, h, inf_singleton]
  norm_num [width, crusadeOf, cut, hc, pathN, pathW]

/-- One edge of weight `1` between the nodes `0` and `1`. -/
def edgeN : ContactNetwork (Fin 2) where
  w u v := if u = v then 0 else 1
  symm u v := by fin_cases u <;> fin_cases v <;> simp
  nonneg u v := by fin_cases u <;> fin_cases v <;> simp
  le_one u v := by fin_cases u <;> fin_cases v <;> simp

-- the fair impedance is the least width, which here exceeds the cut `c({0, 1}) = 0`
example : fairImpedance edgeN (fun _ => (0 : Fin 1)) 1 [] univ = 1 := by
  have ho : orderings (univ : Finset (Fin 2)) = {[0, 1], [1, 0]} := by decide +kernel
  have h : fairOrderings (fun _ => (0 : Fin 1)) 1 [] (univ : Finset (Fin 2)) =
      {[0, 1], [1, 0]} := by
    classical
    unfold fairOrderings
    rw [ho]
    convert Finset.filter_true_of_mem
      (p := fun l => IsFairCrusade (fun _ : Fin 2 => (0 : Fin 1)) 1 [] (crusadeOf l))
      fun _ _ => ⟨List.isChain_singleton _, by simp, by simp⟩
  have h1 : ({0, 1} : Finset (Fin 2))ᶜ = ∅ := by decide
  have h2 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  have h3 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  rw [fairImpedance, h, inf_insert, inf_singleton]
  norm_num [width, crusadeOf, cut, h1, h2, h3, edgeN]

example : fairImpedance pathN grp 1 [] univ = ((impedance pathN.w univ : ℝ) : WithTop ℝ) :=
  fairImpedance_nil pathN grp 1 univ

example : ((impedance pathN.w univ : ℝ) : WithTop ℝ) ≤ fairImpedance pathN grp 1 [2] univ :=
  impedance_le_fairImpedance pathN grp 1 [2] univ

example : fairImpedance pathN grp 2 [2] univ ≤ fairImpedance pathN grp 1 [2] univ :=
  fairImpedance_anti pathN grp [2] (by norm_num) univ

end DomainsTest.Biology.Epidemiology.ImpedanceCuring
