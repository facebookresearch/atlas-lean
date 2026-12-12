/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.HittingTime
public import MathlibExt.Probability.MarkovChain.AbsorptionTimes
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite birth–death chain killed at zero

A downward sweep computes the cost of crossing each edge towards zero. Summing the costs
of the edges below the starting state solves the backward equation, including the one-sided
upper boundary. For unit cost this is the mean of the continuous-time hitting time itself.
-/

@[expose] public section

open Finset Filter MeasureTheory Topology
open scoped ENNReal

namespace ProbabilityTheory.KilledBirthDeath

/-- For real upward rates `b`, downward rates `d` and running costs `f`, the downward edge
cost at `i` with `k` states above it is `f i / d i` at the top, and otherwise
`(f i + b i * edgeCost (k-1) (i+1)) / d i`. Division by zero is totalized to zero.
Sources: Derived from Igelbrink, González Casanova, Smadi and Wakolbinger,
arXiv:2306.00471v3, Lemma 4.1, by grouping the terms of (4.3) by downward edge. -/
noncomputable def edgeCost (b d f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => f i / d i
  | k + 1, i => (f i + b i * edgeCost b d f k (i + 1)) / d i

/-- For arbitrary real rates and costs, the downward edge cost with `k` states above `i` is
`∑_{l=0}^k (∏_{r=0}^{l-1} b(i+r)/d(i+r)) f(i+l)/d(i+l)`. Empty products are one and
real division by zero gives zero. On a finite chain with nonnegative birth rates, zero top
birth rate and positive down-rates on positive states, this is the product form of the Green
kernel before summing over the edges below the initial state.
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3,
Lemma 4.1, (4.3), with a running cost inserted by linearity. -/
theorem edgeCost_eq_sum (b d f : ℕ → ℝ) (k i : ℕ) : edgeCost b d f k i =
    ∑ l ∈ range (k + 1), (∏ r ∈ range l, b (i + r) / d (i + r)) * (f (i + l) / d (i + l)) := by
  induction k generalizing i with
  | zero => simp [edgeCost]
  | succ k ih =>
    rw [edgeCost, ih, sum_range_succ' _ (k + 1)]
    simp only [prod_range_succ', Nat.add_zero, prod_range_zero, one_mul]
    simp only [Nat.add_assoc, Nat.add_comm 1]
    simp only [div_eq_mul_inv, add_mul, mul_sum, sum_mul]
    rw [add_comm (f i * _)]
    congr 1
    apply sum_congr rfl
    intro l _
    ring

/-- The finite Green potential at `j` is the sum, for `i = 1,…,j`, of the edge costs at
`i` with `N-i` states above it. Its finite-chain interpretation uses `j ≤ N`.
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3,
Lemma 4.1 and (4.5); the weighted form is derived here. -/
noncomputable def potential (N : ℕ) (b d f : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ range j, edgeCost b d f (N - (k + 1)) (k + 1)

/-- Suppose the down-rates on `1,…,N` are positive, the birth rates there nonnegative,
and `b i ≥ d i` for `1 ≤ i ≤ L ≤ N`. From `j ≤ L` the unit-cost potential is at least
`j ∑_{n=j}^L 1/d n`. For `j = 0` both sides vanish, using totalized division.
Sources: Derived termwise from Igelbrink, González Casanova, Smadi and Wakolbinger,
arXiv:2306.00471v3, Lemma 4.1, (4.3)–(4.5). -/
theorem potential_lower {N L j : ℕ} {b d : ℕ → ℝ} (hj : j ≤ L) (hL : L ≤ N)
    (hb : ∀ i, 0 < i → i ≤ N → 0 ≤ b i) (hd : ∀ i, 0 < i → i ≤ N → 0 < d i)
    (hbd : ∀ i, 0 < i → i ≤ L → d i ≤ b i) :
    j * (∑ n ∈ Icc j L, 1 / d n) ≤ potential N b d (fun _ => 1) j := by
  unfold potential
  calc
    _ = ∑ _k ∈ range j, (∑ n ∈ Icc j L, 1 / d n) := by simp
    _ ≤ _ := ?_
  apply sum_le_sum
  intro k hk
  have hk' := mem_range.mp hk
  let i := k + 1
  have hi : 0 < i := by omega
  have hij : i ≤ j := by omega
  let F (r : ℕ) := (∏ t ∈ range r, b (i + t) / d (i + t)) / d (i + r)
  rw [edgeCost_eq_sum]
  change _ ≤ ∑ r ∈ range (N - i + 1), _
  calc
    _ ≤ ∑ n ∈ Icc j L, F (n - i) := by
      apply sum_le_sum; intro n hn
      obtain ⟨hnj, hnL⟩ := mem_Icc.mp hn
      have hn' : i + (n - i) = n := by omega
      have hp : 1 ≤ ∏ t ∈ range (n - i), b (i + t) / d (i + t) := by
        apply one_le_prod₀; intro t ht
        have ht' := mem_range.mp ht
        exact (one_le_div (hd _ (by omega) (by omega))).2 (hbd _ (by omega) (by omega))
      simp only [F, hn']
      exact div_le_div_of_nonneg_right hp (hd _ (by omega) (by omega)).le
    _ = ∑ r ∈ (Icc j L).image (fun n => n - i), F r := by
      rw [sum_image]; intro n hn m hm h
      change n - i = m - i at h
      have hn' := (mem_Icc.mp hn).1
      have hm' := (mem_Icc.mp hm).1
      omega
    _ ≤ ∑ r ∈ range (N - i + 1), F r := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro r hr; obtain ⟨n, hn, rfl⟩ := mem_image.mp hr
        have := (mem_Icc.mp hn).2; apply mem_range.mpr; omega
      · intro r hr _
        have hr' := mem_range.mp hr
        apply div_nonneg _ (hd _ (by omega) (by omega)).le
        apply prod_nonneg; intro t ht
        have ht' := mem_range.mp ht
        exact div_nonneg (hb _ (by omega) (by omega)) (hd _ (by omega) (by omega)).le
    _ = _ := by simp [F, i, div_eq_mul_inv]

private theorem difference (N : ℕ) (b d f : ℕ → ℝ) (i : ℕ) :
    potential N b d f (i + 1) - potential N b d f i = edgeCost b d f (N - (i + 1)) (i + 1) := by
  simp [potential, sum_range_succ]

private theorem backward {N : ℕ} {b d f : ℕ → ℝ} (hbN : b N = 0)
    (hd : ∀ i, 0 < i → i ≤ N → 0 < d i) {i : ℕ} (hi : 0 < i) (hiN : i ≤ N) :
    let u := potential N b d f
    d i * (u i - u (i - 1)) = f i + b i * (u (i + 1) - u i) := by
  dsimp only
  have h := difference N b d f (i - 1)
  rw [Nat.sub_add_cancel hi] at h
  rw [h, difference]
  rcases eq_or_lt_of_le hiN with rfl | hlt
  · simp [edgeCost, hbN]
    field_simp [(hd i hi le_rfl).ne']
  · rw [show N - i = (N - (i + 1)) + 1 by omega, edgeCost]
    field_simp [(hd i hi hiN).ne']

private theorem unique {N : ℕ} {b d f u : ℕ → ℝ} (h0 : u 0 = 0) (hbN : b N = 0)
    (hd : ∀ i, 0 < i → i ≤ N → 0 < d i)
    (hu : ∀ i, 0 < i → i ≤ N → d i * (u i - u (i - 1)) = f i + b i * (u (i + 1) - u i))
    {j : ℕ} (hj : j ≤ N) : u j = potential N b d f j := by
  have hdiff (k i : ℕ) (h : i + k = N) (hi : 0 < i) :
      u i - u (i - 1) = edgeCost b d f k i := by
    induction k generalizing i with
    | zero =>
      have hiN : i = N := by omega
      have he := hu i hi (by omega)
      rw [show b i = 0 by simpa only [hiN] using hbN, zero_mul, add_zero] at he
      exact (eq_div_iff (hd i hi (by omega)).ne').2 (by linarith)
    | succ k ih =>
      have he := hu i hi (by omega)
      have hn := ih (i + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hn
      rw [edgeCost, ← hn]
      exact (eq_div_iff (hd i hi (by omega)).ne').2 (by linarith)
  induction j with
  | zero => simpa [potential] using h0
  | succ j ih =>
    have h := hdiff (N - (j + 1)) (j + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel, ih (by omega), ← difference N b d f j] at h
    linarith

private theorem edge_nonneg {N : ℕ} {b d f : ℕ → ℝ} (hb : ∀ i ≤ N, 0 ≤ b i)
    (hd : ∀ i, 0 < i → i ≤ N → 0 < d i) (hf : ∀ i ≤ N, 0 ≤ f i)
    (k i : ℕ) (hi : 0 < i) (hk : i + k ≤ N) : 0 ≤ edgeCost b d f k i := by
  induction k generalizing i with
  | zero => exact div_nonneg (hf i (by omega)) (hd i hi (by omega)).le
  | succ k ih =>
    exact div_nonneg (add_nonneg (hf i (by omega)) (mul_nonneg (hb i (by omega))
      (ih (i + 1) (by omega) (by omega)))) (hd i hi (by omega)).le

private theorem potential_nonneg {N : ℕ} {b d f : ℕ → ℝ} (hb : ∀ i ≤ N, 0 ≤ b i)
    (hd : ∀ i, 0 < i → i ≤ N → 0 < d i) (hf : ∀ i ≤ N, 0 ≤ f i) {j : ℕ} (hj : j ≤ N) :
    0 ≤ potential N b d f j := by
  apply sum_nonneg
  intro k hk
  have := mem_range.mp hk
  exact edge_nonneg hb hd hf _ _ (by omega) (by omega)

/-- The count `k` clipped to the state space `{0,…,N}` is `min k N`.
Sources: Finite state indexing for Igelbrink, González Casanova, Smadi and Wakolbinger,
arXiv:2306.00471v3, §4.1. -/
def state (N k : ℕ) : Fin (N + 1) := ⟨min k N, by omega⟩

/-- On `{0,…,N}`, the generator puts rates `b i`, `d i` at the upward and downward neighbors
(clamped at the endpoints) and subtracts `b i + d i` on the diagonal. At an endpoint an
outward rate thus cancels. With nonnegative rates this is a conservative rate matrix.
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3,
§4.1, general birth–death notation; J. R. Norris, *Markov Chains*, §2.1. -/
noncomputable def generator (N : ℕ) (b d : ℕ → ℝ) (i j : Fin (N + 1)) : ℝ :=
  (if j = state N (i.val + 1) then b i else 0) + (if j = state N (i.val - 1) then d i else 0) -
    (if j = i then b i + d i else 0)

/-- Nonnegative upward and downward rates at every state `0 ≤ i ≤ N` give a rate matrix:
off-diagonal entries are nonnegative and rows sum to zero.
Sources: Derived here from the generator and Norris, *Markov Chains*, §2.1. -/
theorem isRateMatrix {N : ℕ} {b d : ℕ → ℝ} (hb : ∀ i ≤ N, 0 ≤ b i) (hd : ∀ i ≤ N, 0 ≤ d i) :
    IsRateMatrix (generator N b d) := by
  constructor
  · intro i j hij
    have hi : i.val ≤ N := by omega
    have h₁ := hb i hi
    have h₂ := hd i hi
    simp only [generator, ite_eq_right (Ne.symm hij), sub_zero]
    split_ifs <;> positivity
  · intro i
    simp [generator, sum_sub_distrib, sum_add_distrib]

private theorem generator_apply {N : ℕ} (b d : ℕ → ℝ) (u : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (Matrix.mulVec (generator N b d) u) i = b i * (u (state N (i.val + 1)) - u i) -
      d i * (u i - u (state N (i.val - 1))) := by
  simp [Matrix.mulVec, dotProduct, generator, sub_mul, add_mul, ite_mul, sum_sub_distrib,
    sum_add_distrib]
  ring

/-- For a chain on `{0,…,N}` with nonnegative rates, positive down-rates at `1,…,N`, and
`b N = 0`, the extended mean of the first time the chain reaches zero from any state `j`
is the finite Green potential with unit running cost. There is no assumption of absorption
or integrability. Rates out of zero do not affect this first hit.
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3,
Lemma 4.1 and (4.5); Norris, *Markov Chains*, §3.3 (backward equation). -/
theorem mean_hittingTime_zero {N : ℕ} {b d : ℕ → ℝ} (hb : ∀ i ≤ N, 0 ≤ b i)
    (hd₀ : 0 ≤ d 0) (hd : ∀ i, 0 < i → i ≤ N → 0 < d i) (hbN : b N = 0)
    (j : Fin (N + 1)) :
    let hQ := isRateMatrix (d := d) hb (fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact hd₀
      · exact (hd i h hi).le)
    (∫⁻ ω, ctmcHittingTime (generator N b d) j {0} ω ∂ctmcInputMeasure hQ) =
      ENNReal.ofReal (potential N b d (fun _ => 1) j) := by
  intro hQ
  let u := potential N b d (fun _ => 1)
  have hp (i : Fin (N + 1)) : 0 ≤ u i := potential_nonneg hb hd (fun _ _ => zero_le_one) (by omega)
  have hback (i : Fin (N + 1)) (hi : i ∉ ({0} : Set (Fin (N + 1)))) :
      (Matrix.mulVec (generator N b d) (fun k => u k) i) = -1 := by
    have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    have hiN : i.val ≤ N := by omega
    have h := backward (f := fun _ => 1) hbN hd hi0 hiN
    change d i * (u i - u (i.val - 1)) = 1 + b i * (u (i.val + 1) - u i) at h
    rw [generator_apply]
    simp only [state, min_eq_left (show i.val - 1 ≤ N by omega)]
    by_cases htop : i.val = N
    · rw [htop, hbN] at h ⊢; linarith
    · rw [min_eq_left (by omega : i.val + 1 ≤ N)]; linarith
  obtain ⟨hfin, hz, heq⟩ := hQ.ctmcHittingTime_backward hp hback
  let e (i : ℕ) := (∫⁻ ω, ctmcHittingTime (generator N b d) (state N i) {0} ω
    ∂ctmcInputMeasure hQ).toReal
  have hid (i : Fin (N + 1)) : state N i = i := Fin.ext (min_eq_left (by omega))
  have he (i : ℕ) (hi : 0 < i) (hiN : i ≤ N) :
      d i * (e i - e (i - 1)) = 1 + b i * (e (i + 1) - e i) := by
    have hk : (state N i).val = i := min_eq_left hiN
    have h := heq (state N i) (fun h => by
      have h' := congrArg Fin.val (Set.mem_singleton_iff.mp h)
      simp only [hk, Fin.val_zero] at h'; omega)
    rw [generator_apply] at h
    change b (state N i).val * (e ((state N i).val + 1) - e i) -
      d (state N i).val * (e i - e ((state N i).val - 1)) = -1 at h
    rw [hk] at h
    linarith
  have hzero : state N 0 = 0 := Fin.ext (Nat.zero_min N)
  have he0 : e 0 = 0 := by simpa only [e, hzero] using hz 0 (by simp)
  have heval := unique he0 hbN hd he (j := j.val) (by omega)
  simp only [e, hid] at heval
  rw [← heval, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfin j))]

/-- The embedded jump chain of the generator stopped at zero: both rates at zero are set to
zero and `ctmcJumpMatrix` normalizes the off-diagonal rates. Assume `b i ≥ 0` on `0,…,N` and
`d i > 0` on `1,…,N`. From `0 < i < N` the up and down probabilities are proportional to
`b i` and `d i`. From `N > 0` the next state is `N−1` with probability one, even if `b N ≠ 0`:
the outward rate cancels in the generator and is not a jump. Zero stays at zero.
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3, §4.5,
proof of Lemma 4.1; Norris, *Markov Chains*, §2.6. -/
noncomputable def jumpChain {N : ℕ} {b d : ℕ → ℝ} (hb : ∀ i ≤ N, 0 ≤ b i)
    (hd : ∀ i, 0 < i → i ≤ N → 0 < d i) : StochasticMatrix N :=
  let Q := generator N (Function.update b 0 0) (Function.update d 0 0)
  have hQ : IsRateMatrix Q := isRateMatrix
    (fun i hi => by by_cases h : i = 0 <;> simp [Function.update, h, hb i hi])
    (fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · simp
      · simpa [Function.update, h.ne'] using (hd i h hi).le)
  { prob := ctmcJumpMatrix Q, nonneg := hQ.ctmcJumpMatrix_nonneg, row_sum := hQ.sum_ctmcJumpMatrix }

private theorem jump_zero {N : ℕ} {b d : ℕ → ℝ} (hb : ∀ i ≤ N, 0 ≤ b i)
    (hd : ∀ i, 0 < i → i ≤ N → 0 < d i) (j : Fin (N + 1)) :
    (jumpChain hb hd).prob 0 j = if j = 0 then 1 else 0 := by
  simp [jumpChain, ctmcJumpMatrix, generator, eq_comm]

private theorem jump_prob {N : ℕ} {b d : ℕ → ℝ} (hb : ∀ i ≤ N, 0 ≤ b i)
    (hd : ∀ i, 0 < i → i ≤ N → 0 < d i) (hbN : b N = 0) {i : Fin (N + 1)}
    (hi : i ≠ 0) (j : Fin (N + 1)) : (jumpChain hb hd).prob i j =
      ((if j = state N (i.val + 1) then b i else 0) +
        (if j = state N (i.val - 1) then d i else 0)) / (b i + d i) := by
  have hval : i.val ≠ 0 := fun h => hi (Fin.ext h)
  have hdown : i ≠ state N (i.val - 1) := by
    intro h
    have he := congrArg Fin.val h
    change i.val = min (i.val - 1) N at he
    omega
  have hup : (if i = state N (i.val + 1) then b i else 0) = 0 := by
    split_ifs with h
    · have he := congrArg Fin.val h
      change i.val = min (i.val + 1) N at he
      exact (congrArg b (by omega : i.val = N)).trans hbN
    · rfl
  have hpos := add_pos_of_nonneg_of_pos (hb i (by omega))
    (hd i (Nat.pos_of_ne_zero hval) (by omega))
  let Q := generator N (Function.update b 0 0) (Function.update d 0 0)
  have hdiag : Q i i = -(b i + d i) := by
    simp [Q, generator, Function.update, hval, hdown, hup]
  change ctmcJumpMatrix Q i j = _
  unfold ctmcJumpMatrix
  rw [hdiag, ite_eq_right (neg_ne_zero.mpr hpos.ne'), neg_neg]
  by_cases hij : i = j
  · subst j; simp [hup, hdown]
  · simp [Q, generator, Function.update, hval, hij, Ne.symm hij]

private theorem jump_apply {N : ℕ} {b d : ℕ → ℝ} (hb : ∀ i ≤ N, 0 ≤ b i)
    (hd : ∀ i, 0 < i → i ≤ N → 0 < d i) (hbN : b N = 0) (u : Fin (N + 1) → ℝ)
    {i : Fin (N + 1)} (hi : i ≠ 0) : ∑ j, (jumpChain hb hd).prob i j * u j =
      (b i * u (state N (i.val + 1)) + d i * u (state N (i.val - 1))) / (b i + d i) := by
  simp [jump_prob hb hd hbN hi, div_mul_eq_mul_div, ← sum_div, add_mul, ite_mul, sum_add_distrib]

private theorem edge_zero (b d : ℕ → ℝ) (k i : ℕ) : edgeCost b d (fun _ => 0) k i = 0 := by
  induction k generalizing i with
  | zero => simp [edgeCost]
  | succ k ih => simp [edgeCost, ih]

private theorem tendsto_absorption {N : ℕ} {b d : ℕ → ℝ} (hb : ∀ i ≤ N, 0 ≤ b i)
    (hd : ∀ i, 0 < i → i ≤ N → 0 < d i) (hbN : b N = 0) (j : Fin (N + 1)) :
    Tendsto (fun t => (jumpChain hb hd).matPow t j 0) atTop (𝓝 1) := by
  let P := jumpChain hb hd
  have hP : P.toMatrix ∈ Matrix.rowStochastic ℝ (Fin (N + 1)) :=
    Matrix.mem_rowStochastic_iff_sum.2 ⟨P.nonneg, P.row_sum⟩
  have h00 : P.toMatrix 0 0 = 1 := by simp [P, StochasticMatrix.toMatrix, jump_zero]
  let v (i : Fin (N + 1)) := limUnder atTop (fun t : ℕ => (P.toMatrix ^ t) i 0)
  let u (i : ℕ) := v (state N i) - 1
  have hu0 : u 0 = 0 := by
    have h := Matrix.limUnder_pow_apply_self_of_absorbing hP h00
    simpa [u, v, state] using sub_eq_zero.mpr h
  have hdiff (i : ℕ) (hi : 0 < i) (hN : i ≤ N) :
      d i * (u i - u (i - 1)) = 0 + b i * (u (i + 1) - u i) := by
    have hs : (state N i).val = i := min_eq_left hN
    have hne : state N i ≠ 0 := fun h => (Nat.ne_of_gt hi) (hs.symm.trans (congrArg Fin.val h))
    have h := Matrix.limUnder_pow_apply_eq_sum_of_absorbing hP h00 (state N i)
    change v (state N i) = ∑ k, (jumpChain hb hd).prob (state N i) k * v k at h
    rw [jump_apply hb hd hbN v hne, hs] at h
    have he := (eq_div_iff (add_pos_of_nonneg_of_pos (hb i hN) (hd i hi hN)).ne').1 h
    dsimp only [u]; linarith
  have hval := unique hu0 hbN hd hdiff (j := j.val) (by omega)
  have hs : state N j = j := Fin.ext (min_eq_left (by omega))
  simp only [u, hs, potential, edge_zero, sum_const_zero, sub_eq_zero] at hval
  change Tendsto (fun t => P.matPow t j 0) atTop (𝓝 1)
  simpa only [P.matPow_eq_pow, ← hval, v] using Matrix.tendsto_pow_apply_of_absorbing hP h00 j

/-- With `b ≥ 0` on `{0,…,N}`, `b N = 0`, positive `d` on `{1,…,N}`, any positive target
`n` and starting state `j`, the sum over jump indices `t ≥ 0` of the probabilities of being
at `n` is the finite potential for running cost `(b n + d n)` at `n` and zero elsewhere.
The sum counts the initial visit if `j = n` and is zero for a target beyond `N`.
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3,
§4.5, (4.31)–(4.37); the series counts visits of the embedded chain. -/
theorem hasSum_visits {N : ℕ} {b d : ℕ → ℝ} (hb : ∀ i ≤ N, 0 ≤ b i)
    (hd : ∀ i, 0 < i → i ≤ N → 0 < d i) (hbN : b N = 0) {n : ℕ} (hn : 0 < n)
    (j : Fin (N + 1)) :
    HasSum (fun t => ∑ k : Fin (N + 1), if k.val = n then (jumpChain hb hd).matPow t j k else 0)
      (potential N b d (fun k => if k = n then b k + d k else 0) j) := by
  let P := jumpChain hb hd
  let f (k : ℕ) : ℝ := if k = n then 1 else 0
  let u := potential N b d (fun k => if k = n then b k + d k else 0)
  have hz : u 0 = 0 := by simp [u, potential]
  have heq (i : Fin (N + 1)) : u i = f i + ∑ k, P.prob i k * u k := by
    by_cases h : i = 0
    · subst i; simp [P, jump_zero, f, Nat.ne_of_lt hn, hz]
    have hi := Nat.pos_of_ne_zero (fun h₀ : i.val = 0 => h (Fin.ext h₀))
    have hN : i.val ≤ N := by omega
    have hpos := add_pos_of_nonneg_of_pos (hb i hN) (hd i hi hN)
    have hdif := backward (f := fun k => if k = n then b k + d k else 0) hbN hd hi hN
    change d i * (u i - u (i.val - 1)) = _ + b i * (u (i.val + 1) - u i) at hdif
    change u i = f i + ∑ k, (jumpChain hb hd).prob i k * u k
    rw [jump_apply hb hd hbN _ h, ← sub_eq_iff_eq_add', eq_div_iff hpos.ne']
    simp only [state, min_eq_left (by omega : i.val - 1 ≤ N)]
    by_cases ht : i.val = N
    · rw [ht, hbN] at hdif ⊢; simp only [f]; split_ifs at * <;> linarith
    · rw [min_eq_left (by omega : i.val + 1 ≤ N)]; simp only [f]; split_ifs at * <;> linarith
  have hlim (i : Fin (N + 1)) : Tendsto (fun t => ∑ k, P.matPow t i k * u k) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _k : Fin (N + 1), (0 : ℝ) by simp]
    apply tendsto_finsetSum
    intro k _
    by_cases hk : k = 0
    · subst k; simp [hz]
    have hle (t : ℕ) : P.matPow t i k ≤ 1 - P.matPow t i 0 := by
      have h := sum_le_sum_of_subset_of_nonneg (subset_univ ({k, 0} : Finset (Fin (N + 1))))
        (fun l _ _ => P.matPow_nonneg t i l)
      rw [sum_pair hk, P.matPow_row_sum] at h; linarith
    have hzero : Tendsto (fun t => P.matPow t i k) atTop (𝓝 0) := squeeze_zero
      (fun t => P.matPow_nonneg t i k) hle (by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_absorption hb hd hbN i))
    simpa using hzero.mul_const (u k)
  have h := P.hasSum_matPow_mul_of_poisson (f := fun k => f k.val) (u := fun k => u k.val)
    (fun k => by simp [f]; split_ifs <;> norm_num) heq hlim j
  simpa only [f, mul_ite, mul_one, mul_zero] using h

/-- At target `1` the finite visit potential from every `1 ≤ j ≤ N` is
`(b 1 + d 1) / d 1`, when the top up-rate vanishes and down-rates are positive on `1,…,N`.
The identity is algebraic. If birth rates on `0,…,N` are also nonnegative, its right side is
the reciprocal of the probability of jumping from `1` to the absorbing state `0`.
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3,
Lemma 4.1 and (4.31)–(4.35) at state one. -/
theorem visits_one {N j : ℕ} {b d : ℕ → ℝ} (hd : ∀ i, 0 < i → i ≤ N → 0 < d i)
    (hbN : b N = 0) (hj : 0 < j) (hN : j ≤ N) :
    potential N b d (fun k => if k = 1 then b k + d k else 0) j = (b 1 + d 1) / d 1 := by
  let u (i : ℕ) : ℝ := if i = 0 then 0 else (b 1 + d 1) / d 1
  have h := unique (u := u) (f := fun k => if k = 1 then b k + d k else 0)
    (by simp [u]) hbN hd (fun i hi hiN => ?_) hN
  · simpa [u, hj.ne'] using h.symm
  · by_cases h : i = 1
    · subst i; simp [u]; field_simp [(hd 1 (by decide) hiN).ne']
    · have hpred : i - 1 ≠ 0 := by omega
      simp [u, h, hi.ne', hpred]

end ProbabilityTheory.KilledBirthDeath
