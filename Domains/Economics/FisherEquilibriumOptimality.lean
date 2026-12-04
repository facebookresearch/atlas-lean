/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.LinearFisherMarketEisenbergGale

@[expose] public section

/-! # Equilibria are Eisenberg–Gale optima (sufficiency)

Let `(p, x)` be an equilibrium of a linear Fisher market. Every price is positive
(`IsEquilibrium.price_pos`), every good is fully sold, every buyer receives positive utility,
and the equilibrium prices bound the marginal rates of every buyer:
`budget i * utility i j ≤ p j * (utility i ⬝ᵥ x i)` for every buyer `i` and good `j`, with
equality whenever `0 < x i j`. In Vazirani's §5.2, with `p` in the role of the dual variables of
program (5.1), condition (i) asks for nonnegative prices, condition (ii) for every positively
priced good to be fully sold, and conditions (iii) and (iv) for the rate bound
`utility i j / (utility i ⬝ᵥ x i) ≤ p j / budget i` and for its equality whenever `0 < x i j`;
the positivity of the prices and the full sale of every good are derived in the proof of
Theorem 5.1.

The rate bound and a total price at most the total budget make a feasible `x` optimal. On a
feasible allocation the rate bound forces positive utilities and positive prices: budgets are
positive, every buyer values some good and every good is valued by some buyer. For a feasible `y`
giving every buyer positive utility, the tangent bound for the concave logarithm,
`log a ≤ log b + (a - b) / b`, together with the certificate gives
`budget i * log (utility i ⬝ᵥ y i) ≤ budget i * log (utility i ⬝ᵥ x i) + p ⬝ᵥ y i - budget i`.
Summing over buyers, the value `∑ j, p j * ∑ i, y i j` of what `y` hands out is at most the
total price `∑ j, p j`, which at an equilibrium equals the total budget. This proves
`IsEquilibrium.isEisenbergGaleOptimal`, the sufficiency half of the Eisenberg–Gale theorem;
with the necessity half (`IsEisenbergGaleOptimal.exists_isEquilibrium`) the optima of the program
are exactly the equilibrium allocations.

The argument uses the market's actual budgets and compares with every feasible allocation of
positive utilities; it does not invoke the Karush–Kuhn–Tucker sufficiency theorem. Whether the
program has an optimum, and uniqueness of utilities and prices, are not treated here.

## Main results

* `LinearFisherMarket.isEisenbergGaleOptimal_of_price_certificate`: a feasible allocation with
  prices bounding the marginal rates and of total at most the total budget is optimal; positive
  utilities and prices follow from the rate bound.
* `LinearFisherMarket.IsEquilibrium.utility_pos`: at an equilibrium every buyer has positive
  utility.
* `LinearFisherMarket.IsEquilibrium.budget_mul_utility_le` and
  `LinearFisherMarket.IsEquilibrium.price_ratio_le`: the equilibrium prices bound the marginal
  rates, with equality on the goods a buyer receives.
* `LinearFisherMarket.IsEquilibrium.sum_price_eq`: at an equilibrium the prices add up to the
  total budget.
* `LinearFisherMarket.IsEquilibrium.isEisenbergGaleOptimal`: an equilibrium allocation is an
  optimal solution of the Eisenberg–Gale program.
* `LinearFisherMarket.isEisenbergGaleOptimal_iff_exists_isEquilibrium`: an allocation is optimal
  if and only if it is an equilibrium allocation for some prices.
* `LinearFisherMarket.isEisenbergGaleOptimal_iff_exists_price_ratio_le`: an allocation is optimal
  if and only if it is feasible, gives positive utilities and has positive prices satisfying the
  marginal-rate conditions with every good fully sold.

## References

* V. V. Vazirani, *Combinatorial algorithms for market equilibria*, Chapter 5 of
  _Algorithmic Game Theory_, edited by N. Nisan, T. Roughgarden, É. Tardos and
  V. V. Vazirani, Cambridge University Press, 2007, §5.2: the Eisenberg–Gale program (5.1), the
  conditions (i)–(iv) and Theorem 5.1.
* S. Boyd and L. Vandenberghe, _Convex Optimization_, Cambridge University Press, 2004, §3.1.3:
  the first-order condition `f y ≤ f x + f' x * (y - x)` for a concave function, here the
  logarithm.
* E. Eisenberg and D. Gale, *Consensus of subjective probabilities: the pari-mutuel method*,
  _Ann. Math. Statist._ 30 (1959), 165–168.
-/

namespace MathlibExt.Economics

open Matrix

namespace LinearFisherMarket

variable {B G : Type*} [Fintype B] [Fintype G]
  {M : LinearFisherMarket B G}

/-- The tangent bound for the logarithm at a positive point `b`. -/
private theorem log_le_log_add_sub_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log a ≤ Real.log b + (a - b) / b := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have e : (a - b) / b = a / b - 1 := by rw [sub_div, div_self hb.ne']
  rw [e]
  linarith

/-- Summing the price total from full sales and exhausted budgets. -/
private theorem sum_price_eq_of_clear {p : G → ℝ} {x : B → G → ℝ}
    (hfull : ∀ j, ∑ i, x i j = 1) (hspend : ∀ i, ∑ j, p j * x i j = M.budget i) :
    ∑ j, p j = ∑ i, M.budget i := by
  calc ∑ j, p j = ∑ j, p j * ∑ i, x i j :=
        Finset.sum_congr rfl (fun j _ => by rw [hfull j, mul_one])
    _ = ∑ i, ∑ j, p j * x i j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ => Finset.mul_sum _ _ _)
    _ = ∑ i, M.budget i := Finset.sum_congr rfl (fun i _ => hspend i)

/-- **Price certificate for the Eisenberg–Gale program.** Let `x` be a feasible allocation and
let `p` be prices whose total is at most the total budget and which bound every marginal rate:
`budget i * utility i j ≤ p j * (utility i ⬝ᵥ x i)`. Then `x` is an optimal solution of the
Eisenberg–Gale program. The rate bound forces every utility `utility i ⬝ᵥ x i` to be positive,
buyer `i` valuing some good and having a positive budget, and then every price to be positive,
every good being valued by some buyer. The proof compares `x` with every feasible allocation of
positive utilities through the tangent bound for the logarithm. -/
theorem isEisenbergGaleOptimal_of_price_certificate {p : G → ℝ} {x : B → G → ℝ}
    (hx : IsFeasible x) (hsum : ∑ j, p j ≤ ∑ i, M.budget i)
    (hcert : ∀ i j, M.budget i * M.utility i j ≤ p j * (M.utility i ⬝ᵥ x i)) :
    M.IsEisenbergGaleOptimal x := by
  have hu : ∀ i, 0 < M.utility i ⬝ᵥ x i := by
    intro i
    obtain ⟨k, hk⟩ := M.exists_valued_good i
    have hpos : 0 < p k * (M.utility i ⬝ᵥ x i) :=
      lt_of_lt_of_le (mul_pos (M.budget_pos i) hk) (hcert i k)
    have hnn : 0 ≤ M.utility i ⬝ᵥ x i :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (M.utility_nonneg i j) (hx.1 i j))
    rcases hnn.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hpos
      exact absurd hpos (lt_irrefl 0)
  have hp : ∀ j, 0 ≤ p j := by
    intro j
    obtain ⟨i, hi⟩ := M.exists_valuing_buyer j
    have hpos : 0 < p j * (M.utility i ⬝ᵥ x i) :=
      lt_of_lt_of_le (mul_pos (M.budget_pos i) hi) (hcert i j)
    have hU := hu i
    by_contra hneg
    have hneg' : p j ≤ 0 := (not_le.mp hneg).le
    have : p j * (M.utility i ⬝ᵥ x i) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg' hU.le
    linarith
  refine ⟨hx, hu, ?_⟩
  intro y hy hyu
  obtain ⟨hynn, hysupply⟩ := hy
  have hterm : ∀ i, M.budget i * Real.log (M.utility i ⬝ᵥ y i)
      ≤ M.budget i * Real.log (M.utility i ⬝ᵥ x i) + ∑ j, p j * y i j - M.budget i := by
    intro i
    have hU := hu i
    have hb := M.budget_pos i
    have htan := log_le_log_add_sub_div (hyu i) hU
    have h1 : M.budget i * Real.log (M.utility i ⬝ᵥ y i)
        ≤ M.budget i * (Real.log (M.utility i ⬝ᵥ x i)
          + (M.utility i ⬝ᵥ y i - M.utility i ⬝ᵥ x i) / (M.utility i ⬝ᵥ x i)) :=
      mul_le_mul_of_nonneg_left htan hb.le
    have h2 : M.budget i * (Real.log (M.utility i ⬝ᵥ x i)
          + (M.utility i ⬝ᵥ y i - M.utility i ⬝ᵥ x i) / (M.utility i ⬝ᵥ x i))
        = M.budget i * Real.log (M.utility i ⬝ᵥ x i)
          + M.budget i * (M.utility i ⬝ᵥ y i) / (M.utility i ⬝ᵥ x i) - M.budget i := by
      rw [mul_add, sub_div, div_self hU.ne', mul_sub, mul_one, mul_div_assoc]
      ring
    have h3 : M.budget i * (M.utility i ⬝ᵥ y i) / (M.utility i ⬝ᵥ x i)
        ≤ ∑ j, p j * y i j := by
      rw [div_le_iff₀ hU]
      have hdot : M.utility i ⬝ᵥ y i = ∑ j, M.utility i j * y i j := rfl
      rw [hdot, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      calc M.budget i * (M.utility i j * y i j)
          = (M.budget i * M.utility i j) * y i j := by ring
        _ ≤ (p j * (M.utility i ⬝ᵥ x i)) * y i j :=
          mul_le_mul_of_nonneg_right (hcert i j) (hynn i j)
        _ = p j * y i j * (M.utility i ⬝ᵥ x i) := by ring
    linarith
  change ∑ i, M.budget i * Real.log (M.utility i ⬝ᵥ y i)
    ≤ ∑ i, M.budget i * Real.log (M.utility i ⬝ᵥ x i)
  have hsumle : ∑ i, M.budget i * Real.log (M.utility i ⬝ᵥ y i)
      ≤ ∑ i, (M.budget i * Real.log (M.utility i ⬝ᵥ x i) + ∑ j, p j * y i j
        - M.budget i) :=
    Finset.sum_le_sum (fun i _ => hterm i)
  have hsplit : ∑ i, (M.budget i * Real.log (M.utility i ⬝ᵥ x i) + ∑ j, p j * y i j
        - M.budget i)
      = ∑ i, M.budget i * Real.log (M.utility i ⬝ᵥ x i) + ∑ i, ∑ j, p j * y i j
        - ∑ i, M.budget i := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hswap : ∑ i, ∑ j, p j * y i j = ∑ j, p j * ∑ i, y i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
  have hval : ∑ j, p j * ∑ i, y i j ≤ ∑ j, p j := by
    apply Finset.sum_le_sum
    intro j _
    calc p j * ∑ i, y i j ≤ p j * 1 := mul_le_mul_of_nonneg_left (hysupply j) (hp j)
      _ = p j := mul_one _
  linarith

/-- Summing the marginal-rate comparisons of one buyer over her bundle. -/
private theorem mul_dotProduct_le_of_ratio {u p v : G → ℝ} (hv : ∀ j, 0 ≤ v j)
    (hratio : ∀ j, 0 < v j → ∀ k, u k * p j ≤ u j * p k) (k : G) :
    u k * (p ⬝ᵥ v) ≤ p k * (u ⬝ᵥ v) := by
  simp only [dotProduct, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rcases (hv j).lt_or_eq with h | h
  · calc u k * (p j * v j) = (u k * p j) * v j := by ring
      _ ≤ (u j * p k) * v j := mul_le_mul_of_nonneg_right (hratio j h k) (hv j)
      _ = p k * (u j * v j) := by ring
  · rw [← h]
    simp

/-- Summing the marginal-rate comparisons of a good the buyer receives over her bundle. -/
private theorem mul_dotProduct_le_of_ratio' {u p v : G → ℝ} (hv : ∀ j, 0 ≤ v j) {j : G}
    (hratio : ∀ k, u k * p j ≤ u j * p k) :
    p j * (u ⬝ᵥ v) ≤ u j * (p ⬝ᵥ v) := by
  simp only [dotProduct, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  calc p j * (u k * v k) = (u k * p j) * v k := by ring
    _ ≤ (u j * p k) * v k := mul_le_mul_of_nonneg_right (hratio k) (hv k)
    _ = u j * (p k * v k) := by ring

/-- **Equilibrium prices bound the marginal rates.** At an equilibrium `(p, x)`,
`budget i * utility i j ≤ p j * (utility i ⬝ᵥ x i)` for every buyer `i` and good `j`: summing the
maximum-bang-per-buck comparisons of buyer `i` over her bundle, whose cost is her budget. -/
theorem IsEquilibrium.budget_mul_utility_le {p : G → ℝ} {x : B → G → ℝ}
    (h : M.IsEquilibrium p x) (i : B) (j : G) :
    M.budget i * M.utility i j ≤ p j * (M.utility i ⬝ᵥ x i) := by
  obtain ⟨-, ⟨hnn, -⟩, -, hratio, hspend⟩ :=
    M.isEquilibrium_iff_satisfiesEquilibriumConditions.mp h
  have hle := mul_dotProduct_le_of_ratio (hnn i) (hratio i) j
  rw [hspend i] at hle
  calc M.budget i * M.utility i j = M.utility i j * M.budget i := mul_comm _ _
    _ ≤ p j * (M.utility i ⬝ᵥ x i) := hle

/-- **Equilibrium utilities are positive.** At an equilibrium every buyer receives positive
utility: she values some good, whose price is positive, and the marginal-rate bound
`budget i * utility i j ≤ p j * (utility i ⬝ᵥ x i)` has a positive left side. -/
theorem IsEquilibrium.utility_pos {p : G → ℝ} {x : B → G → ℝ}
    (h : M.IsEquilibrium p x) (i : B) : 0 < M.utility i ⬝ᵥ x i := by
  obtain ⟨k, hk⟩ := M.exists_valued_good i
  have hb := h.budget_mul_utility_le i k
  have hpk := h.price_pos k
  have h0 : 0 < M.budget i * M.utility i k := mul_pos (M.budget_pos i) hk
  by_contra hle
  have hle' : M.utility i ⬝ᵥ x i ≤ 0 := not_lt.mp hle
  have : p k * (M.utility i ⬝ᵥ x i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpk.le hle'
  linarith

/-- **The equilibrium prices are the marginal-rate prices.** At an equilibrium `(p, x)`,
`budget i * utility i j / (utility i ⬝ᵥ x i) ≤ p j` for every buyer `i` and good `j`, with
equality whenever `0 < x i j`: the same conditions as
`IsEisenbergGaleOptimal.exists_price_ratio_le`, for the given prices `p`. -/
theorem IsEquilibrium.price_ratio_le {p : G → ℝ} {x : B → G → ℝ}
    (h : M.IsEquilibrium p x) :
    (∀ i j, M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i) ≤ p j) ∧
      ∀ i j, 0 < x i j → M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i) = p j := by
  refine ⟨fun i j => (div_le_iff₀ (h.utility_pos i)).mpr (h.budget_mul_utility_le i j), ?_⟩
  intro i j hxij
  apply le_antisymm ((div_le_iff₀ (h.utility_pos i)).mpr (h.budget_mul_utility_le i j))
  rw [le_div_iff₀ (h.utility_pos i)]
  obtain ⟨-, ⟨hnn, -⟩, -, hratio, hspend⟩ :=
    M.isEquilibrium_iff_satisfiesEquilibriumConditions.mp h
  have hle := mul_dotProduct_le_of_ratio' (hnn i) (hratio i j hxij)
  rw [hspend i] at hle
  calc p j * (M.utility i ⬝ᵥ x i) ≤ M.utility i j * M.budget i := hle
    _ = M.budget i * M.utility i j := mul_comm _ _

/-- **Equilibrium prices add up to the total budget.** At an equilibrium every good is fully
sold and every buyer spends her budget, so `∑ j, p j = ∑ i, budget i`. -/
theorem IsEquilibrium.sum_price_eq {p : G → ℝ} {x : B → G → ℝ}
    (h : M.IsEquilibrium p x) : ∑ j, p j = ∑ i, M.budget i := by
  obtain ⟨-, -, hclear, -, hspend⟩ := M.isEquilibrium_iff_satisfiesEquilibriumConditions.mp h
  exact sum_price_eq_of_clear (fun j => hclear j (h.price_pos j)) hspend

/-- **Sufficiency in the Eisenberg–Gale theorem.** An equilibrium allocation of a linear Fisher
market is an optimal solution of the Eisenberg–Gale program. -/
theorem IsEquilibrium.isEisenbergGaleOptimal {p : G → ℝ} {x : B → G → ℝ}
    (h : M.IsEquilibrium p x) : M.IsEisenbergGaleOptimal x :=
  isEisenbergGaleOptimal_of_price_certificate h.2.1 h.sum_price_eq.le h.budget_mul_utility_le

/-- **The Eisenberg–Gale theorem.** An allocation is an optimal solution of the Eisenberg–Gale
program if and only if it is an equilibrium allocation for some prices. -/
theorem isEisenbergGaleOptimal_iff_exists_isEquilibrium {x : B → G → ℝ} :
    M.IsEisenbergGaleOptimal x ↔ ∃ p, M.IsEquilibrium p x :=
  ⟨fun hx => hx.exists_isEquilibrium, fun ⟨_, h⟩ => h.isEisenbergGaleOptimal⟩

/-- **Optimality conditions of the Eisenberg–Gale program.** An allocation `x` is optimal if and
only if it is feasible, gives every buyer positive utility, and has positive prices `p` with
`budget i * utility i j / (utility i ⬝ᵥ x i) ≤ p j` for every buyer and good, equality whenever
`0 < x i j`, and every good fully sold. These are conditions (iii) and (iv) of Vazirani, §5.2,
with conditions (i) and (ii) in the stronger form, positive prices and every good fully sold,
that the proof of Theorem 5.1 derives. -/
theorem isEisenbergGaleOptimal_iff_exists_price_ratio_le {x : B → G → ℝ} :
    M.IsEisenbergGaleOptimal x ↔ IsFeasible x ∧ (∀ i, 0 < M.utility i ⬝ᵥ x i) ∧
      ∃ p : G → ℝ, (∀ j, 0 < p j) ∧
        (∀ i j, M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i) ≤ p j) ∧
        (∀ i j, 0 < x i j → M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i) = p j) ∧
        (∀ j, ∑ i, x i j = 1) := by
  constructor
  · intro hx
    exact ⟨hx.1, hx.2.1, hx.exists_price_ratio_le⟩
  · rintro ⟨hfeas, hu, p, -, hle, heq, hfull⟩
    have hspend : ∀ i, ∑ j, p j * x i j = M.budget i := by
      intro i
      calc ∑ j, p j * x i j
          = ∑ j, M.budget i / (M.utility i ⬝ᵥ x i) * (M.utility i j * x i j) := by
            apply Finset.sum_congr rfl
            intro j _
            rcases (hfeas.1 i j).lt_or_eq with h | h
            · rw [← heq i j h]
              ring
            · rw [← h]
              ring
        _ = M.budget i / (M.utility i ⬝ᵥ x i) * (M.utility i ⬝ᵥ x i) :=
            (Finset.mul_sum _ _ _).symm
        _ = M.budget i := div_mul_cancel₀ _ (hu i).ne'
    exact isEisenbergGaleOptimal_of_price_certificate hfeas
      (sum_price_eq_of_clear hfull hspend).le (fun i j => (div_le_iff₀ (hu i)).mp (hle i j))

end LinearFisherMarket

end MathlibExt.Economics
