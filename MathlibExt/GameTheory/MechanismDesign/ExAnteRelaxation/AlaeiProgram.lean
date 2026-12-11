/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiUpper
public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.Triangular
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # `ρ = 1 + V(Q⁻¹(1))` bounds the triangular program

`isTriangularAPBound_alaeiRho`: for every triangular instance (`v̄ᵢ ≥ 0`, `q̄ᵢ ≥ 0`, `∑ q̄ ≤ 1`)
and every bound `M` on its anonymous-pricing revenues `triPriceRev v̄ q̄ p` at all positive prices
`p`, the objective `∑ v̄ q̄` of program (P3) is at most `ρ M`. This is the upper half of
Theorem 1.1 of Alaei, Hartline, Niazadeh, Pountourakis and Yuan (arXiv:1507.02615v1; the
numbering here is that version's) for the algebraic program (P3), whose feasible points are real
vectors, not auctions. With the reduction of `Triangular` (Lemma 3.1, proved there for regular
continuous densities on compact intervals) it gives `exAnteRevenue_le_alaeiRho_mul`: for such
bidders the ex ante relaxation, a supremum over ex ante feasible sale probabilities, is at most
`ρ` times any bound on the expected revenues of anonymous prices. `ρ` is the number
`1 + V(Q⁻¹(1))`; the numerical evaluation in the source is not an equality used here.

This file proves only the upper bound: `alaeiRho` is a sufficient constant for the program, and
the bound transfers to compact regular densities. It does not prove that `alaeiRho` is the least
such constant. The finite four-bidder certificate of `Triangular`
(`lowerBound_four_of_isTriangularAPBound`) gives the separate strict lower bound `2.38 < ρ`.

## Proof

For `M > 0`, scale the values to normalize the bound to `1`. For `M = 0` no scaling is needed.
At a price `p > 1` the normalized constraint
`p (1 - ∏ (1 - s i)) ≤ 1` gives `∏ (1 - s i) ≥ (p-1)/p`, and each active factor satisfies
`(1 - s i)(1 + r i / p) ≤ 1` (the dropped `(1 - q̄ i)` of Lemma 3.2), so
`∑_{v̄ i ≥ p} log (1 + r i / p) ≤ log (p/(p-1))`. Each `r i ≤ 1` (the price `v̄ i` alone). Sort
the agents by decreasing value (`Tuple.sort`) and apply `sorted_sum_le_alaeiRho`.
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open Real Set Finset

section Constraints

variable {κ : Type*} [Fintype κ]

theorem prod_one_sub_le_one_sub {s : κ → ℝ} (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1)
    (i : κ) : ∏ j, (1 - s j) ≤ 1 - s i := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h1 : ∏ j ∈ Finset.univ.erase i, (1 - s j) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => sub_nonneg.2 (hs j).2) fun j _ => by linarith [(hs j).1]
  have h0 : 0 ≤ 1 - s i := sub_nonneg.2 (hs i).2
  nlinarith

/-- **A posted price alone.** Let `v j ≥ 0` and `0 ≤ q j ≤ 1` for every bidder `j`. For a bidder
`i` with `v i > 0`, `v i * q i ≤ triPriceRev v q (v i)`. At the price `v i`, bidder `i` accepts
with probability `q i`, so the probability that at least one bidder accepts is at least `q i`.
This does not specify the winner. For `v i = 0` the product is `0`.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs.
anonymous pricing, arXiv:1507.02615v1, proof of Lemma 3.2 in Appendix A ("`v̄ᵢ′ q̄ᵢ′ ≤ 1` for
all `i`" for a feasible point of (P3)). When `v i ≥ 1`, apply (P3.1) at `v i`; when `v i < 1`,
nonnegativity and `q i ≤ 1` give `v i * q i ≤ v i < 1` without using (P3.1). -/
theorem mul_le_triPriceRev {v q : κ → ℝ} (hv : ∀ i, 0 ≤ v i) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1)
    (i : κ) (hvi : 0 < v i) : v i * q i ≤ triPriceRev v q (v i) := by
  classical
  have hs : ∀ j, triSale (v j) (q j) (v i) ∈ Icc (0 : ℝ) 1 := fun j => triSale_mem (hv j) (hq j) hvi
  have hsi : triSale (v i) (q i) (v i) = q i := by
    unfold triSale
    simp only [lt_irrefl, ↓reduceIte]
    have : v i * (1 - q i) + v i * q i = v i := by ring
    rw [this]; field_simp
  have := prod_one_sub_le_one_sub hs i
  unfold triPriceRev priceRev
  rw [hsi] at this
  nlinarith

/-- **The logarithmic price constraint.** Let `v i ≥ 0` and `0 ≤ q i ≤ 1` for every bidder `i`,
and let `p > 1` with `triPriceRev v q p ≤ 1`. Then
`∑ᵢ log (1 + (if p ≤ v i then v i * q i / p else 0)) ≤ log (p / (p - 1))`: only the bidders with
`v i ≥ p` contribute.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs.
anonymous pricing, arXiv:1507.02615v1, §3 and inequality (17) of Appendix A: the constraint
(P3.1) rearranged and relaxed by dropping the factors `1 - q̄ᵢ` (the second relaxation before
program (P4)). The source states (17) for all `p > 0`; its right side `ln (p/(p - 1))` is a real
logarithm of a positive argument, among positive prices, only for `p > 1`. A bidder with `q i = 1`,
where the source's factor has denominator `0`, is covered by the total formula of `triSale`. -/
theorem sum_log_le_of_triPriceRev_le_one {v q : κ → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) {p : ℝ} (hp : 1 < p) (hrev : triPriceRev v q p ≤ 1) :
    ∑ i, log (1 + (if p ≤ v i then v i * q i / p else 0)) ≤ log (p / (p - 1)) := by
  have hp0 : 0 < p := by linarith
  set s : κ → ℝ := fun i => triSale (v i) (q i) p with hsdef
  set a : κ → ℝ := fun i => if p ≤ v i then v i * q i / p else 0 with hadef
  have hs : ∀ i, s i ∈ Icc (0 : ℝ) 1 := fun i => triSale_mem (hv i) (hq i) hp0
  have ha : ∀ i, 0 ≤ a i := fun i => by
    simp only [hadef]; split_ifs
    · exact div_nonneg (mul_nonneg (hv i) (hq i).1) hp0.le
    · exact le_rfl
  -- `∏ (1 - s) ≥ (p-1)/p`
  have hprod : (p - 1) / p ≤ ∏ i, (1 - s i) := by
    unfold triPriceRev priceRev at hrev
    rw [div_le_iff₀ hp0]
    change p * (1 - ∏ i, (1 - s i)) ≤ 1 at hrev
    nlinarith
  -- each factor `(1 - s i)(1 + a i) ≤ 1`
  have hfac : ∀ i, (1 - s i) * (1 + a i) ≤ 1 := by
    intro i
    simp only [hsdef, hadef, triSale]
    by_cases hi : v i < p
    · simp [hi, not_le.2 hi]
    · have hpi : p ≤ v i := not_lt.1 hi
      simp only [hi, hpi, ↓reduceIte]
      have hvi : 0 < v i := by linarith
      have hr0 : 0 ≤ v i * q i := mul_nonneg hvi.le (hq i).1
      have hq1 : 0 ≤ 1 - q i := sub_nonneg.2 (hq i).2
      have hD : 0 < p * (1 - q i) + v i * q i := by
        rcases eq_or_lt_of_le hq1 with h | h
        · have : q i = 1 := by linarith
          rw [this]; nlinarith
        · positivity
      have e : 1 - v i * q i / (p * (1 - q i) + v i * q i) =
          p * (1 - q i) / (p * (1 - q i) + v i * q i) := by field_simp; ring
      rw [e, div_mul_eq_mul_div, div_le_one hD]
      have : p * (1 - q i) * (1 + v i * q i / p) = (1 - q i) * (p + v i * q i) := by
        field_simp
      rw [this]
      nlinarith [mul_nonneg (hq i).1 hr0]
  have hprodle : (∏ i, (1 - s i)) * ∏ i, (1 + a i) ≤ 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_one₀ (fun i _ => mul_nonneg (sub_nonneg.2 (hs i).2)
      (by linarith [ha i])) fun i _ => hfac i
  have hppos : 0 < (p - 1) / p := div_pos (by linarith) hp0
  have hA : ∏ i, (1 + a i) ≤ p / (p - 1) := by
    have h1 : ∏ i, (1 + a i) ≤ 1 / ∏ i, (1 - s i) := by
      rw [le_div_iff₀ (lt_of_lt_of_le hppos hprod)]; linarith
    refine h1.trans ?_
    rw [div_le_div_iff₀ (lt_of_lt_of_le hppos hprod) (by linarith)]
    rw [div_le_iff₀ hp0] at hprod
    linarith
  have hpos : ∀ i ∈ Finset.univ, 1 + a i ≠ 0 := fun i _ => by linarith [ha i]
  rw [← log_prod hpos]
  exact log_le_log (Finset.prod_pos fun i _ => by linarith [ha i]) hA

end Constraints

/-! ### The normalized bound -/

/-- **Values in a given order.** For a permutation `σ` of `Fin n` and `g : Fin n → ℝ`,
`sortedSeq σ g k = g (σ k)` for natural
`k < n` and `0` for `k ≥ n`: the values of `g` listed in the order `σ`. -/
noncomputable def sortedSeq {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : k < n then g (σ ⟨k, h⟩) else 0

theorem sortedSeq_of_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : Fin n → ℝ) {k : ℕ} (h : k < n) :
    sortedSeq σ g k = g (σ ⟨k, h⟩) := by
  simp [sortedSeq, h]

theorem sum_sortedSeq {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : Fin n → ℝ) :
    ∑ k ∈ range n, sortedSeq σ g k = ∑ i, g i := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => sortedSeq σ g k) n]
  simp only [sortedSeq_of_lt σ g (Fin.is_lt _), Fin.eta]
  exact Equiv.sum_comp σ g

/-- **`ρ` bounds a normalized triangular instance.** Let `v q : Fin n → ℝ` with `v i ≥ 0`,
`q i ≥ 0` and `∑ q i ≤ 1`. If `triPriceRev v q p ≤ 1` at every positive price `p`, then
`∑ v i * q i ≤ alaeiRho`.

The objective `∑ v i * q i` is the ex ante revenue (6) of the triangular instance at this one
vector `q`, a number of the program, not the supremum `exAnteRevenue` over capacities; no
mechanism allocation is optimized in this objective. The price constraint holds at every positive
price. The source imposes (P3.1) for `p ≥ 1`; at `0 < p < 1` a sale has probability at most one,
so price revenue is at most `p < 1`. It can equal `p` if the sale is certain.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs.
anonymous pricing, arXiv:1507.02615v1, program (P3) with the optimal anonymous revenue
normalized to `1`. -/
theorem sum_le_alaeiRho_of_triPriceRev_le_one {n : ℕ} {v q : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hq0 : ∀ i, 0 ≤ q i) (hcap : ∑ i, q i ≤ 1) (hrev : ∀ p, 0 < p → triPriceRev v q p ≤ 1) :
    ∑ i, v i * q i ≤ alaeiRho := by
  classical
  have hq : ∀ i, q i ∈ Icc (0 : ℝ) 1 := (show IsExAnteFeasible q from ⟨hq0, hcap⟩).mem_Icc
  -- sort by decreasing value
  set σ := Tuple.sort fun i => -v i with hσ
  have hmono : Monotone ((fun i => -v i) ∘ σ) := Tuple.monotone_sort _
  have hanti : ∀ i k, i ≤ k → k < n → sortedSeq σ v k ≤ sortedSeq σ v i := by
    intro i k hik hk
    have := hmono (show (⟨i, by omega⟩ : Fin n) ≤ ⟨k, hk⟩ from hik)
    simp only [Function.comp] at this
    rw [sortedSeq_of_lt σ v hk, sortedSeq_of_lt σ v (by omega)]
    linarith
  have hrr_eq : ∀ k < n, sortedSeq σ (fun i => v i * q i) k =
      sortedSeq σ v k * sortedSeq σ q k := fun k hk => by
    rw [sortedSeq_of_lt σ _ hk, sortedSeq_of_lt σ v hk, sortedSeq_of_lt σ q hk]
  have hr0 : ∀ k < n, 0 ≤ sortedSeq σ (fun i => v i * q i) k := fun k hk => by
    rw [sortedSeq_of_lt σ _ hk]
    exact mul_nonneg (hv _) (hq0 _)
  have hr1 : ∀ k < n, sortedSeq σ (fun i => v i * q i) k ≤ 1 := by
    intro k hk
    rw [sortedSeq_of_lt σ _ hk]
    rcases eq_or_lt_of_le (hv (σ ⟨k, hk⟩)) with h | h
    · rw [← h, zero_mul]; exact zero_le_one
    · exact (mul_le_triPriceRev hv hq _ h).trans (hrev _ h)
  have hqq0 : ∀ k < n, 0 ≤ sortedSeq σ q k := fun k hk => by
    rw [sortedSeq_of_lt σ q hk]; exact hq0 _
  have hcapn : ∑ k ∈ range n, sortedSeq σ q k ≤ 1 := by rw [sum_sortedSeq]; exact hcap
  -- the sorted price constraints
  have hcon : ∀ k < n, 1 < sortedSeq σ v k →
      ∑ i ∈ range (k + 1), log (1 + sortedSeq σ (fun i => v i * q i) i / sortedSeq σ v k) ≤
        log (sortedSeq σ v k / (sortedSeq σ v k - 1)) := by
    intro k hk hwk
    set p := sortedSeq σ v k with hp
    have hc := sum_log_le_of_triPriceRev_le_one hv hq hwk (hrev p (by linarith))
    set A : Fin n → ℝ := fun i => log (1 + (if p ≤ v i then v i * q i / p else 0)) with hA
    have hA0 : ∀ i, 0 ≤ A i := fun i => by
      simp only [hA]
      refine log_nonneg ?_
      split_ifs
      · linarith [div_nonneg (mul_nonneg (hv i) (hq0 i)) (show 0 ≤ p by linarith)]
      · linarith
    have hprefix : ∀ i ∈ range (k + 1),
        log (1 + sortedSeq σ (fun i => v i * q i) i / p) = sortedSeq σ A i := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
      have hin : i < n := by omega
      rw [sortedSeq_of_lt σ A hin, sortedSeq_of_lt σ _ hin]
      have hact : p ≤ v (σ ⟨i, hin⟩) := by
        have := hanti i k hik hk
        rw [sortedSeq_of_lt σ v hin] at this
        exact this
      simp only [hA, hact, ↓reduceIte]
    rw [sum_congr rfl hprefix]
    calc ∑ i ∈ range (k + 1), sortedSeq σ A i ≤ ∑ i ∈ range n, sortedSeq σ A i :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun i hi _ => by
            rw [sortedSeq_of_lt σ A (mem_range.1 hi)]; exact hA0 _
      _ = ∑ i, A i := sum_sortedSeq σ A
      _ ≤ log (p / (p - 1)) := hc
  have hmain := sorted_sum_le_alaeiRho (n := n) (w := sortedSeq σ v)
    (r := sortedSeq σ (fun i => v i * q i)) (q := sortedSeq σ q) hanti hr0 hr1
    (fun k hk => (hrr_eq k hk).le) hqq0 hcapn hcon
  rwa [sum_sortedSeq] at hmain

/-! ### Scaling -/

theorem triSale_div {v q p M : ℝ} (hM : 0 < M) : triSale (v / M) q p = triSale v q (p * M) := by
  unfold triSale
  have hlt : v / M < p ↔ v < p * M := div_lt_iff₀ hM
  by_cases h : v < p * M
  · simp only [hlt.2 h, h, ↓reduceIte]
  · simp only [show ¬ v / M < p from fun h' => h (hlt.1 h'), h, ↓reduceIte]
    have hM' : M ≠ 0 := hM.ne'
    rcases eq_or_ne (p * M * (1 - q) + v * q) 0 with h0 | h0
    · have : p * (1 - q) + v / M * q = 0 := by
        have : p * (1 - q) + v / M * q = (p * M * (1 - q) + v * q) / M := by field_simp
        rw [this, h0, zero_div]
      rw [this, h0, div_zero, div_zero]
    · field_simp

/-- **Theorem 1.1, upper bound, for program (P3).** `IsTriangularAPBound alaeiRho`: for every `n`,
all `v q : Fin n → ℝ` with `v i ≥ 0`, `q i ≥ 0` and `∑ q i ≤ 1`, and every real `M` with
`triPriceRev v q p ≤ M` at every positive price `p`, `∑ v i * q i ≤ alaeiRho * M`, where
`alaeiRho = 1 + V(Q⁻¹(1))`.

This bounds the value of the algebraic program (P3); the transfer to regular bidders is
`exAnteRevenue_le_alaeiRho_mul`. It proves only that `alaeiRho` is a bound, not that it is the
least one. The finite certificate `lowerBound_four_of_isTriangularAPBound` gives `2.38 < ρ`.
The source normalizes the optimal anonymous revenue to `1`; here `M` is any bound, and `M = 0`
(every positive price earns `0`) is treated separately.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs.
anonymous pricing, arXiv:1507.02615v1, Theorem 1.1 (upper bound) and §3. -/
theorem isTriangularAPBound_alaeiRho : IsTriangularAPBound alaeiRho := by
  intro n v q hv hq0 hcap M hM
  have hq : ∀ i, q i ∈ Icc (0 : ℝ) 1 := (show IsExAnteFeasible q from ⟨hq0, hcap⟩).mem_Icc
  have hM0 : 0 ≤ M := by
    have := hM 1 one_pos
    refine le_trans ?_ this
    unfold triPriceRev priceRev
    have : ∏ i, (1 - triSale (v i) (q i) 1) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => sub_nonneg.2 (triSale_mem (hv i) (hq i) one_pos).2)
        fun i _ => by linarith [(triSale_mem (hv i) (hq i) one_pos).1]
    linarith
  rcases eq_or_lt_of_le hM0 with hM0' | hMpos
  · -- `M = 0`: every revenue is `0`
    rw [← hM0', mul_zero]
    refine Finset.sum_nonpos fun i _ => ?_
    rcases eq_or_lt_of_le (hv i) with h | h
    · rw [← h, zero_mul]
    · have := (mul_le_triPriceRev hv hq i h).trans (hM _ h)
      linarith
  · -- scale values by `1/M`
    have hscaled : ∀ p, 0 < p → triPriceRev (fun i => v i / M) q p ≤ 1 := by
      intro p hp
      have h := hM (p * M) (mul_pos hp hMpos)
      unfold triPriceRev priceRev at h ⊢
      simp only [triSale_div hMpos]
      rw [← div_le_one hMpos] at h
      have e : p * M * (1 - ∏ i, (1 - triSale (v i) (q i) (p * M))) / M =
          p * (1 - ∏ i, (1 - triSale (v i) (q i) (p * M))) := by field_simp
      rw [e] at h; exact h
    have := sum_le_alaeiRho_of_triPriceRev_le_one (v := fun i => v i / M)
      (fun i => div_nonneg (hv i) hMpos.le) hq0 hcap hscaled
    have e : ∑ i, v i / M * q i = (∑ i, v i * q i) / M := by
      rw [Finset.sum_div]; congr 1; funext i; ring
    rw [e, div_le_iff₀ hMpos] at this
    exact this

/-- **Ex ante relaxation versus anonymous pricing, with `ρ`.** Let finitely many bidders `i` have
densities `f i` that are continuous and positive on `[a i, b i]`, with `0 ≤ a i < b i` and
`∫_{a i}^{b i} f i = 1`, and revenue curves `R i` (`IsDensityRevenueCurve`) that are concave on
`[0, 1]`, that is, regular bidders. If `M` bounds the anonymous pricing revenue
`p (1 - ∏ i, (1 - saleProb (f i) (a i) (b i) p))` at every positive price `p`, then
`exAnteRevenue R ≤ alaeiRho * M`.

`exAnteRevenue R` is the ex ante relaxation, the supremum of `∑ i, R i (q i)` over ex ante
feasible `q` for these fixed revenue curves, not the objective at one vector `q`, and
`p (1 - ∏ i, (1 - saleProb (f i) (a i) (b i) p))` is the expected revenue of posting the price `p`
to independent bidders with these densities. This transfers the upper bound to this class of
regular densities, a subclass of the source's regular distributions; it proves no converse.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs.
anonymous pricing, arXiv:1507.02615v1, Theorem 1.1 (upper bound) with Lemma 3.1, for this class
of densities. -/
theorem exAnteRevenue_le_alaeiRho_mul {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} {a b : ι → ℝ} (hab : ∀ i, a i < b i) (ha : ∀ i, 0 ≤ a i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    {R : ι → ℝ → ℝ} (hRc : ∀ i, IsDensityRevenueCurve (f i) (a i) (b i) (R i))
    (hconc : ∀ i, ConcaveOn ℝ (Icc 0 1) (R i)) {M : ℝ}
    (hM : ∀ p, 0 < p → priceRev (fun i => saleProb (f i) (a i) (b i) p) p ≤ M) :
    exAnteRevenue R ≤ alaeiRho * M :=
  exAnteRevenue_le_mul_of_isTriangularAPBound hab ha hfc hfpos hf1 hRc hconc
    isTriangularAPBound_alaeiRho hM

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
