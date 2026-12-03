/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Domains.Economics.Consumer.ExpenditureDuality

@[expose] public section

/-!
# Linear Fisher markets and the Eisenberg–Gale program

A *linear Fisher market* has finitely many buyers `i : B`, buyer `i` holding a budget
`budget i > 0`, and finitely many divisible goods `j : G`, each in unit supply. Buyer `i` values
a bundle `y : G → ℝ` at `utility i ⬝ᵥ y = ∑ j, utility i j * y j`, with `utility i j ≥ 0`;
every buyer values some good and every good is valued by some buyer. Prices are vectors
`p : G → ℝ` and allocations are matrices `x : B → G → ℝ`, buyer `i` receiving the bundle `x i`.

`LinearFisherMarket.IsEquilibrium` is the market equilibrium: prices are nonnegative, the
allocation is feasible (nonnegative, with no good oversold), every buyer's bundle maximizes her
utility among the nonnegative bundles of cost at most her budget (the demand predicate
`Economics.Consumer.IsMarshallianDemand`, as in `ExchangeEconomy.IsWalrasianEquilibrium`), and
every good with a positive price is fully sold. `LinearFisherMarket.SatisfiesEquilibriumConditions`
is the equilibrium of Chakrabarty, Devanur and Vazirani, given by three conditions: every
positively priced good is fully sold, a buyer receives only goods with the highest
utility-to-price ratio, and every buyer spends her whole budget. The ratio condition is stated
in the cross-multiplied form `utility i k * p j ≤ utility i j * p k`, which for positive prices
says `utility i j / p j ≥ utility i k / p k` and involves no division.

The Eisenberg–Gale program maximizes `∑ i, budget i * log (utility i ⬝ᵥ x i)` over the feasible
allocations. Its objective is `-∞` unless every buyer receives positive utility, so
`LinearFisherMarket.IsEisenbergGaleOptimal` asks for a feasible allocation with positive
utilities whose objective is at least that of every feasible allocation with positive
utilities; `LinearFisherMarket.exists_isFeasible_forall_pos` shows that feasible allocations
with positive utilities exist (not that an optimum does).

## Main definitions and results

* `LinearFisherMarket`: the market, with its standing assumptions as fields.
* `LinearFisherMarket.IsFeasible`, `LinearFisherMarket.IsEquilibrium` and
  `LinearFisherMarket.SatisfiesEquilibriumConditions`.
* `LinearFisherMarket.IsEquilibrium.price_pos`: at an equilibrium every price is positive.
* `LinearFisherMarket.SatisfiesEquilibriumConditions.price_pos`: the three conditions force
  positive prices.
* `LinearFisherMarket.isEquilibrium_iff_satisfiesEquilibriumConditions`: the two definitions
  agree (both sides force positive prices).
* `LinearFisherMarket.isEquilibrium_iff_satisfiesEquilibriumConditions_of_pos`: the same
  agreement under an explicit positive-prices hypothesis.
* `LinearFisherMarket.eisenbergGaleObjective` and `LinearFisherMarket.IsEisenbergGaleOptimal`:
  the Eisenberg–Gale program.

## References

* D. Chakrabarty, N. R. Devanur and V. V. Vazirani, *Rationality and strongly polynomial
  solvability of Eisenberg–Gale markets with two agents*, §2.1: the linear Fisher market, the
  equilibrium conditions (1)–(3) and the convex program (4). The numbering "§2.1" and
  "(1)–(4)" refers to the authors' preprint (www-dev.ics.uci.edu EG2.pdf); the journal
  version is SIAM J. Discrete Math. 24(3) (2010), 1117–1136, doi:10.1137/070693072.
* E. Eisenberg and D. Gale, "Consensus of subjective probabilities: the pari-mutuel method",
  *Ann. Math. Statist.* 30 (1959), 165–168.
-/

namespace MathlibExt.Economics

open Matrix

/-- **Linear Fisher market.** Finitely many buyers `i : B` with budgets and finitely many
divisible goods `j : G`, each in unit supply; buyer `i` values one unit of good `j` at
`utility i j` and a bundle `y : G → ℝ` at `utility i ⬝ᵥ y` (the model of Chakrabarty, Devanur
and Vazirani, §2.1). Positive budgets, nonnegative utilities, every buyer valuing some good
and every good valued by some buyer are non-degeneracy assumptions added here; the last is
as in Vazirani, _Algorithmic Game Theory_ (CUP 2007), ch. 5, §5.2. -/
structure LinearFisherMarket (B G : Type*) where
  /-- The budget (money) of each buyer. -/
  budget : B → ℝ
  /-- `utility i j` is buyer `i`'s utility for one unit of good `j`. -/
  utility : B → G → ℝ
  /-- Every budget is positive. -/
  budget_pos : ∀ i, 0 < budget i
  /-- Utilities are nonnegative. -/
  utility_nonneg : ∀ i j, 0 ≤ utility i j
  /-- Every buyer values some good. -/
  exists_valued_good : ∀ i, ∃ j, 0 < utility i j
  /-- Every good is valued by some buyer. -/
  exists_valuing_buyer : ∀ j, ∃ i, 0 < utility i j

namespace LinearFisherMarket

variable {B G : Type*} [Fintype B] [Fintype G]

/-- **Feasible allocation.** The allocation `x`, giving buyer `i` the bundle `x i`, is feasible
if it is nonnegative and no good is oversold: `∑ i, x i j ≤ 1` for every good `j`, the supply of
every good being one unit. -/
def IsFeasible (x : B → G → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ ∀ j, ∑ i, x i j ≤ 1

variable (M : LinearFisherMarket B G)

/-- **Equilibrium of a linear Fisher market.** Prices `p` and an allocation `x` form an
equilibrium if prices are nonnegative, `x` is feasible, each buyer's bundle `x i` maximizes her
utility `utility i ⬝ᵥ y` among the nonnegative bundles `y` of cost `p ⬝ᵥ y` at most her budget,
`x i` itself being such a bundle, and every good with a positive price is fully sold. -/
def IsEquilibrium (p : G → ℝ) (x : B → G → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ IsFeasible x ∧
    (∀ i, _root_.Economics.Consumer.IsMarshallianDemand (fun y => M.utility i ⬝ᵥ y)
      {z | 0 ≤ z} p (M.budget i) (x i)) ∧
    ∀ j, 0 < p j → ∑ i, x i j = 1

/-- **The equilibrium conditions of Chakrabarty, Devanur and Vazirani.** Prices `p ≥ 0` and a
feasible allocation `x` satisfy conditions (1)–(3) of their §2.1: (1) every good with a positive
price is fully sold; (2) a buyer receives only goods with the highest utility-to-price ratio,
stated as `utility i k * p j ≤ utility i j * p k` for every good `k` whenever `0 < x i j`, the
form of `utility i j / p j ≥ utility i k / p k` without division; (3) every buyer spends exactly
her budget. -/
def SatisfiesEquilibriumConditions (p : G → ℝ) (x : B → G → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ IsFeasible x ∧
    (∀ j, 0 < p j → ∑ i, x i j = 1) ∧
    (∀ i j, 0 < x i j → ∀ k, M.utility i k * p j ≤ M.utility i j * p k) ∧
    ∀ i, p ⬝ᵥ x i = M.budget i

/-- **Equilibrium prices are positive.** At an equilibrium of a linear Fisher market every price
is positive: a good with price zero is valued by some buyer, who could add it to her bundle for
free. -/
theorem IsEquilibrium.price_pos {M : LinearFisherMarket B G} {p : G → ℝ} {x : B → G → ℝ}
    (h : M.IsEquilibrium p x) (j : G) : 0 < p j := by
  classical
  obtain ⟨hp0, -, hdem, -⟩ := h
  by_contra hc
  push Not at hc
  have hpj : p j = 0 := le_antisymm hc (hp0 j)
  obtain ⟨i, huij⟩ := M.exists_valuing_buyer j
  obtain ⟨hmem, hmax⟩ := hdem i
  obtain ⟨hxiX, hxicost⟩ := hmem
  have hsingle : (0 : G → ℝ) ≤ Pi.single j (1 : ℝ) := Pi.single_nonneg.mpr zero_le_one
  have hymem : x i + Pi.single j 1 ∈
      MathlibExt.Economics.Consumer.budgetSet {z | 0 ≤ z} p (M.budget i) := by
    refine ⟨add_nonneg hxiX hsingle, ?_⟩
    rw [dotProduct_add, dotProduct_single, hpj]
    simpa using hxicost
  have hlt : M.utility i ⬝ᵥ x i < M.utility i ⬝ᵥ (x i + Pi.single j 1) := by
    rw [dotProduct_add, dotProduct_single]
    have hpos : 0 < M.utility i j * 1 := by rw [mul_one]; exact huij
    exact lt_add_of_pos_right _ hpos
  exact (not_le_of_gt hlt) (hmax _ hymem)

/-- **The equilibrium conditions force positive prices.** If prices `p` and an allocation `x`
satisfy the three equilibrium conditions, every price is positive: a buyer who values a good of
price zero spends her positive budget on some good of positive price, whose utility-to-price
ratio is then lower than that of the free good. -/
theorem SatisfiesEquilibriumConditions.price_pos {M : LinearFisherMarket B G} {p : G → ℝ}
    {x : B → G → ℝ} (h : M.SatisfiesEquilibriumConditions p x) (j : G) : 0 < p j := by
  obtain ⟨hp0, hfeas, -, hratio, hspend⟩ := h
  obtain ⟨hnn, -⟩ := hfeas
  by_contra hc
  push Not at hc
  have hpj : p j = 0 := le_antisymm hc (hp0 j)
  obtain ⟨i, huij⟩ := M.exists_valuing_buyer j
  have hpos_sum : 0 < p ⬝ᵥ x i := by
    rw [hspend i]
    exact M.budget_pos i
  unfold dotProduct at hpos_sum
  have hex : ∃ k, 0 < p k * x i k := by
    by_contra hall
    push Not at hall
    have hle : ∑ k, p k * x i k ≤ 0 := Finset.sum_nonpos (fun k _ => hall k)
    exact lt_irrefl _ (lt_of_lt_of_le hpos_sum hle)
  obtain ⟨k, hterm⟩ := hex
  have hpk : 0 < p k := by
    by_contra hle
    push Not at hle
    have h0 : p k = 0 := le_antisymm hle (hp0 k)
    rw [h0, zero_mul] at hterm
    exact lt_irrefl _ hterm
  have hxk : 0 < x i k := by
    by_contra hle
    push Not at hle
    have h0 : x i k = 0 := le_antisymm hle (hnn i k)
    rw [h0, mul_zero] at hterm
    exact lt_irrefl _ hterm
  have hrat := hratio i k hxk j
  rw [hpj, mul_zero] at hrat
  have hpos : 0 < M.utility i j * p k := mul_pos huij hpk
  exact lt_irrefl _ (lt_of_lt_of_le hpos hrat)

/-- **The two definitions of equilibrium agree for positive prices.** For positive prices `p`,
the pair `(p, x)` is an equilibrium of the linear Fisher market if and only if it satisfies the
three equilibrium conditions of Chakrabarty, Devanur and Vazirani. -/
theorem isEquilibrium_iff_satisfiesEquilibriumConditions_of_pos {p : G → ℝ} {x : B → G → ℝ}
    (hp : ∀ j, 0 < p j) : M.IsEquilibrium p x ↔ M.SatisfiesEquilibriumConditions p x := by
  classical
  constructor
  · intro h
    obtain ⟨hp0, hfeas, hdem, hclear⟩ := h
    refine ⟨fun j => (hp j).le, hfeas, hclear, ?_, ?_⟩
    · intro i j hxj k
      by_cases hkj : k = j
      · subst hkj
        exact le_refl _
      obtain ⟨hmem, hmax⟩ := hdem i
      obtain ⟨hxiX, hxicost⟩ := hmem
      by_contra hle
      push Not at hle
      have hpk : 0 < p k := hp k
      have hpk_ne : p k ≠ 0 := ne_of_gt hpk
      have hc_nonneg : 0 ≤ x i j * p j / p k :=
        div_nonneg (mul_nonneg (le_of_lt hxj) (hp j).le) hpk.le
      set c : ℝ := x i j * p j / p k with hc_def
      have hkc : p k * c = x i j * p j := by
        rw [hc_def, mul_comm (p k), div_mul_cancel₀ _ hpk_ne]
      have hsingle_nn : (0 : G → ℝ) ≤ Pi.single k c := Pi.single_nonneg.mpr hc_nonneg
      have hyX : x i + Pi.single k c - Pi.single j (x i j) ∈ ({z | 0 ≤ z} : Set (G → ℝ)) := by
        intro l
        rw [Pi.sub_apply, Pi.add_apply]
        by_cases hlj : l = j
        · subst hlj
          rw [Pi.single_eq_of_ne (Ne.symm hkj), Pi.single_eq_same, add_sub_cancel_left,
            Pi.zero_apply]
        · rw [Pi.single_eq_of_ne hlj, sub_zero, Pi.zero_apply]
          exact add_nonneg (hxiX l) (hsingle_nn l)
      have hycost_eq : p ⬝ᵥ (x i + Pi.single k c - Pi.single j (x i j)) = p ⬝ᵥ x i := by
        rw [dotProduct_sub, dotProduct_add, dotProduct_single, dotProduct_single, hkc]
        ring
      have hymem : x i + Pi.single k c - Pi.single j (x i j) ∈
          MathlibExt.Economics.Consumer.budgetSet {z | 0 ≤ z} p (M.budget i) :=
        ⟨hyX, by rw [hycost_eq]; exact hxicost⟩
      have huy_eq : M.utility i ⬝ᵥ (x i + Pi.single k c - Pi.single j (x i j))
          = M.utility i ⬝ᵥ x i + M.utility i k * c - M.utility i j * x i j := by
        rw [dotProduct_sub, dotProduct_add, dotProduct_single, dotProduct_single]
      have hlt : M.utility i ⬝ᵥ x i
          < M.utility i ⬝ᵥ (x i + Pi.single k c - Pi.single j (x i j)) := by
        rw [huy_eq]
        suffices h : M.utility i j * x i j < M.utility i k * c by linarith
        rw [hc_def]
        have e1 : M.utility i k * (x i j * p j / p k)
            = (x i j * (M.utility i k * p j)) / p k := by ring
        rw [e1, lt_div_iff₀ hpk]
        have e2 : (M.utility i j * x i j) * p k = x i j * (M.utility i j * p k) := by ring
        rw [e2]
        exact mul_lt_mul_of_pos_left hle hxj
      exact (not_le_of_gt hlt) (hmax _ hymem)
    · intro i
      obtain ⟨hmem, hmax⟩ := hdem i
      obtain ⟨hxiX, hxicost⟩ := hmem
      by_contra hne
      have hlt_cost : p ⬝ᵥ x i < M.budget i := lt_of_le_of_ne' hxicost (Ne.symm hne)
      obtain ⟨j, huj⟩ := M.exists_valued_good i
      have hpj : 0 < p j := hp j
      have hpj_ne : p j ≠ 0 := ne_of_gt hpj
      have hslack : 0 < M.budget i - p ⬝ᵥ x i := sub_pos.mpr hlt_cost
      set t : ℝ := (M.budget i - p ⬝ᵥ x i) / p j with ht_def
      have ht_pos : 0 < t := by
        rw [ht_def]
        exact div_pos hslack hpj
      have hsingle : (0 : G → ℝ) ≤ Pi.single j t := Pi.single_nonneg.mpr ht_pos.le
      have hpt : p j * t = M.budget i - p ⬝ᵥ x i := by
        rw [ht_def, mul_comm (p j), div_mul_cancel₀ _ hpj_ne]
      have hymem : x i + Pi.single j t ∈
          MathlibExt.Economics.Consumer.budgetSet {z | 0 ≤ z} p (M.budget i) := by
        refine ⟨add_nonneg hxiX hsingle, ?_⟩
        rw [dotProduct_add, dotProduct_single, hpt]
        linarith
      have hlt : M.utility i ⬝ᵥ x i < M.utility i ⬝ᵥ (x i + Pi.single j t) := by
        rw [dotProduct_add, dotProduct_single]
        have hpos : 0 < M.utility i j * t := mul_pos huj ht_pos
        exact lt_add_of_pos_right _ hpos
      exact (not_le_of_gt hlt) (hmax _ hymem)
  · intro h
    obtain ⟨hp0, hfeas, hclear, hratio, hspend⟩ := h
    have hnn : ∀ i j, 0 ≤ x i j := hfeas.1
    refine ⟨hp0, hfeas, ?_, hclear⟩
    intro i
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro l
      exact hnn i l
    · rw [hspend i]
    · intro y hymem
      obtain ⟨hyX, hycost⟩ := hymem
      change M.utility i ⬝ᵥ y ≤ M.utility i ⬝ᵥ x i
      have hex : ∃ j, 0 < x i j := by
        by_contra hall
        push Not at hall
        have h0 : ∀ j, x i j = 0 := fun j => le_antisymm (hall j) (hnn i j)
        have hxi0 : x i = 0 := by
          funext j
          exact h0 j
        have hs := hspend i
        rw [hxi0, dotProduct_zero] at hs
        have hb := M.budget_pos i
        linarith
      obtain ⟨js, hxjs⟩ := hex
      have hjs : 0 < p js := hp js
      have hr_nonneg : 0 ≤ M.utility i js / p js :=
        div_nonneg (M.utility_nonneg i js) hjs.le
      have hbound : ∀ k, M.utility i k ≤ (M.utility i js / p js) * p k := by
        intro k
        have h := hratio i js hxjs k
        rw [div_mul_eq_mul_div, le_div_iff₀ hjs]
        exact h
      have hterm : ∀ j, (M.utility i js / p js) * p j * x i j
          = M.utility i j * x i j := by
        intro j
        by_cases h0 : x i j = 0
        · rw [h0, mul_zero, mul_zero]
        · have hpos : 0 < x i j := lt_of_le_of_ne' (hnn i j) h0
          have h1 := hratio i j hpos js
          have h2 := hratio i js hxjs j
          have heq : M.utility i js * p j = M.utility i j * p js := le_antisymm h1 h2
          have hjs_ne : p js ≠ 0 := ne_of_gt hjs
          have hcancel : (M.utility i j * p js) / p js = M.utility i j :=
            mul_div_cancel_right₀ _ hjs_ne
          rw [div_mul_eq_mul_div, heq, hcancel]
      have hle1 : M.utility i ⬝ᵥ y ≤ (M.utility i js / p js) * (p ⬝ᵥ y) := by
        unfold dotProduct
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k _
        have hyk : (0 : ℝ) ≤ y k := hyX k
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hbound k) hyk
      have hle2 : (M.utility i js / p js) * (p ⬝ᵥ y)
          ≤ (M.utility i js / p js) * M.budget i :=
        mul_le_mul_of_nonneg_left hycost hr_nonneg
      have heq3 : (M.utility i js / p js) * M.budget i = M.utility i ⬝ᵥ x i := by
        rw [← hspend i]
        unfold dotProduct
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [← mul_assoc]
        exact hterm j
      calc M.utility i ⬝ᵥ y ≤ (M.utility i js / p js) * (p ⬝ᵥ y) := hle1
        _ ≤ (M.utility i js / p js) * M.budget i := hle2
        _ = M.utility i ⬝ᵥ x i := heq3

/-- **The two definitions of equilibrium agree.** The pair `(p, x)` is an equilibrium of the
linear Fisher market if and only if it satisfies the three equilibrium conditions of
Chakrabarty, Devanur and Vazirani; both sides force positive prices. -/
theorem isEquilibrium_iff_satisfiesEquilibriumConditions {p : G → ℝ} {x : B → G → ℝ} :
    M.IsEquilibrium p x ↔ M.SatisfiesEquilibriumConditions p x := by
  constructor
  · intro h
    have hp : ∀ j, 0 < p j := fun j => h.price_pos j
    exact (M.isEquilibrium_iff_satisfiesEquilibriumConditions_of_pos hp).mp h
  · intro h
    have hp : ∀ j, 0 < p j := fun j => h.price_pos j
    exact (M.isEquilibrium_iff_satisfiesEquilibriumConditions_of_pos hp).mpr h

/-- **Eisenberg–Gale objective.** The objective `∑ i, budget i * log (utility i ⬝ᵥ x i)` of the
Eisenberg–Gale program (program (4) of Chakrabarty, Devanur and Vazirani), with the utility
`f i` of buyer `i` replaced by `utility i ⬝ᵥ x i`. It is the program's objective at the
allocations giving every buyer positive utility; elsewhere the program's objective is `-∞`, and
the value of this function there (computed with `Real.log 0 = 0`) is not used. -/
noncomputable def eisenbergGaleObjective (x : B → G → ℝ) : ℝ :=
  ∑ i, M.budget i * Real.log (M.utility i ⬝ᵥ x i)

/-- **Optimal solution of the Eisenberg–Gale program.** A feasible allocation `x` giving every
buyer positive utility is optimal if its objective `eisenbergGaleObjective` is at least that of
every feasible allocation giving every buyer positive utility. Since some feasible allocation
gives every buyer positive utility (`exists_isFeasible_forall_pos`), these are the optimal
solutions of the program, whose objective is `-∞` where some buyer's utility is zero. -/
def IsEisenbergGaleOptimal (x : B → G → ℝ) : Prop :=
  IsFeasible x ∧ (∀ i, 0 < M.utility i ⬝ᵥ x i) ∧
    ∀ y, IsFeasible y → (∀ i, 0 < M.utility i ⬝ᵥ y i) →
      M.eisenbergGaleObjective y ≤ M.eisenbergGaleObjective x

/-- **The Eisenberg–Gale program has allocations with positive utilities.** Some feasible
allocation, for instance the one dividing every good equally among the buyers, gives every buyer
positive utility, so the objective of the program is finite at some feasible allocation. -/
theorem exists_isFeasible_forall_pos :
    ∃ x : B → G → ℝ, IsFeasible x ∧ ∀ i, 0 < M.utility i ⬝ᵥ x i := by
  refine ⟨fun _ _ => 1 / (Fintype.card B : ℝ), ⟨?_, ?_⟩, ?_⟩
  · intro i j
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · intro j
    change ∑ _ : B, (1 : ℝ) / (Fintype.card B : ℝ) ≤ 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    by_cases hn : (Fintype.card B : ℝ) = 0
    · rw [hn, zero_mul]
      exact zero_le_one
    · exact le_of_eq (mul_one_div_cancel hn)
  · intro i
    obtain ⟨js, hjs⟩ := M.exists_valued_good i
    have hnpos : 0 < (Fintype.card B : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
    have h1n : 0 < 1 / (Fintype.card B : ℝ) := div_pos zero_lt_one hnpos
    change 0 < ∑ j, M.utility i j * (1 / (Fintype.card B : ℝ))
    calc (0 : ℝ) < M.utility i js * (1 / (Fintype.card B : ℝ)) := mul_pos hjs h1n
      _ ≤ ∑ j, M.utility i j * (1 / (Fintype.card B : ℝ)) :=
        Finset.single_le_sum (fun j _ => mul_nonneg (M.utility_nonneg i j) h1n.le)
          (Finset.mem_univ js)

end LinearFisherMarket

end MathlibExt.Economics
