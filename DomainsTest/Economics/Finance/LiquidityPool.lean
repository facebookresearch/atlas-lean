/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Finance.LiquidityPool
import Mathlib.Analysis.Real.Sqrt

/-!
# Constant-product liquidity-pool tests

A positive numéraire reserve `q` determines reserves `(1 / q, q)` with product one.
The tests check the pool laws, the fee band, and both finite-path comparisons.
-/

namespace LiquidityPoolTest

open LiquidityPool
open scoped BigOperators

private abbrev State := {q : ℝ // 0 < q}
private abbrev Action := Option (State × State)

private def trade (s t : State) : Action := some (s, t)

private def legal : State → List Action → Prop
  | _, [] => True
  | s, none :: rest => legal s rest
  | s, some (fromState, toState) :: rest => fromState = s ∧ legal toState rest

private def one : State := ⟨1, zero_lt_one⟩
private def two : State := ⟨2, by norm_num⟩
private noncomputable def overshoot : State := ⟨9 / 4, by norm_num⟩

/-- The atomic action stores both states so the trader's payoff is a function of the action. -/
private noncomputable def pool : LiquidityPool State Action where
  initial := one
  null := none
  step s
    | none => s
    | some (_, t) => t
  legal := legal
  dx
    | none => 0
    | some (s, t) => 1 / s.1 - 1 / t.1
  dy
    | none => 0
    | some (s, t) => s.1 - t.1

private theorem trade_legal (s t : State) : pool.legal s [trade s t] := ⟨rfl, trivial⟩

private theorem legal_append (s : State) (w v : List Action)
    (hw : pool.legal s w) (hv : pool.legal (pool.run s w) v) : pool.legal s (w ++ v) := by
  induction w generalizing s with
  | nil => exact hv
  | cons a rest ih =>
    cases a with
    | none => exact ih s hw hv
    | some st =>
      obtain ⟨s', t⟩ := st
      exact ⟨hw.1, ih t hw.2 hv⟩

private theorem payoff (s : State) (w : List Action) (hw : pool.legal s w) :
    pool.x w = 1 / s.1 - 1 / (pool.run s w).1 ∧ pool.y w = s.1 - (pool.run s w).1 := by
  induction w generalizing s with
  | nil => simp [LiquidityPool.x, LiquidityPool.y, LiquidityPool.run]
  | cons a rest ih =>
    cases a with
    | none =>
      simpa [LiquidityPool.x, LiquidityPool.y, LiquidityPool.run, pool] using ih s hw
    | some st =>
      obtain ⟨s', t⟩ := st
      obtain ⟨rfl, hrest⟩ := hw
      obtain ⟨hx, hy⟩ := ih t hrest
      constructor
      · change (1 / s'.1 - 1 / t.1) + pool.x rest = 1 / s'.1 - 1 / (pool.run t rest).1
        rw [hx]
        ring
      · change s'.1 - t.1 + pool.y rest = s'.1 - (pool.run t rest).1
        rw [hy]
        ring

private theorem mark_gap (q t : State) :
    q.1 ^ 2 / t.1 + t.1 - (q.1 ^ 2 / q.1 + q.1) = (t.1 - q.1) ^ 2 / t.1 := by
  field_simp [q.2.ne', t.2.ne']
  ring

private theorem profit_at_zero_fee (s : State) (p : ℝ) (w : List Action)
    (hw : pool.legal s w) :
    pool.profit 0 p w = p / s.1 + s.1 - (p / (pool.run s w).1 + (pool.run s w).1) := by
  obtain ⟨hx, hy⟩ := payoff s w hw
  simp only [LiquidityPool.profit, hx, hy, zero_mul, sub_zero]
  ring

private theorem profit_gap (s q : State) (w : List Action) (hw : pool.legal s w) :
    pool.profit 0 (q.1 ^ 2) [trade s q] - pool.profit 0 (q.1 ^ 2) w =
      ((pool.run s w).1 - q.1) ^ 2 / (pool.run s w).1 := by
  rw [profit_at_zero_fee s _ _ (trade_legal s q), profit_at_zero_fee s _ _ hw]
  have h := mark_gap q (pool.run s w)
  change _ - (q.1 ^ 2 / q.1 + q.1) - _ = _
  linarith

private theorem laws : pool.Laws := by
  refine ⟨fun _ => trivial, fun _ => trivial, fun _ => rfl, rfl, rfl, legal_append, ?_⟩
  intro s p hp
  let q : State := ⟨Real.sqrt p, Real.sqrt_pos.mpr hp⟩
  refine ⟨trade s q, trade_legal s q, fun w hw => ?_⟩
  have h := profit_gap s q w hw
  have hq : q.1 ^ 2 = p := Real.sq_sqrt hp.le
  rw [hq] at h
  have hn := div_nonneg (sq_nonneg ((pool.run s w).1 - q.1)) (pool.run s w).2.le
  linarith

private theorem noArb_at_square (q : State) : pool.NoArb 0 (q.1 ^ 2) q := by
  intro w hw
  have h := profit_gap q q w hw
  have hz : pool.profit 0 (q.1 ^ 2) [trade q q] = 0 := by
    rw [profit_at_zero_fee q _ _ (trade_legal q q)]
    exact sub_self _
  rw [hz] at h
  have hn := div_nonneg (sq_nonneg ((pool.run q w).1 - q.1)) (pool.run q w).2.le
  linarith

private theorem efficient : pool.Efficient :=
  fun q => ⟨q.1 ^ 2, sq_pos_of_pos q.2, noArb_at_square q⟩

private theorem frictionless : pool.Frictionless := by
  intro p hp
  let q : State := ⟨Real.sqrt p, Real.sqrt_pos.mpr hp⟩
  have hq : q.1 ^ 2 = p := Real.sq_sqrt hp.le
  rw [← hq]
  refine ⟨q, noArb_at_square q, fun s hs => ?_⟩
  by_contra hne
  have hval : q.1 ≠ s.1 := fun h => hne (Subtype.ext h.symm)
  have hg := mark_gap q s
  have hpos' := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hval))) s.2
  have htrade := hs [trade s q] (trade_legal s q)
  rw [profit_at_zero_fee s _ _ (trade_legal s q)] at htrade
  change q.1 ^ 2 / s.1 + s.1 - (q.1 ^ 2 / q.1 + q.1) ≤ 0 at htrade
  linarith

private theorem path_independent : pool.PathIndependent := by
  intro s w v hw hv heq
  obtain ⟨hwx, hwy⟩ := payoff s w hw
  obtain ⟨hvx, hvy⟩ := payoff s v hv
  rw [heq] at hwx hwy
  exact ⟨hwx.trans hvx.symm, hwy.trans hvy.symm⟩

private theorem tradable : pool.Tradable :=
  ⟨one, [trade one two], trade_legal one two, trade one two, List.mem_singleton_self _, by
    simp [trade, pool]⟩

example : pool.Laws ∧ pool.Efficient ∧ pool.Frictionless ∧ pool.PathIndependent ∧ pool.Tradable :=
  ⟨laws, efficient, frictionless, path_independent, tradable⟩


private noncomputable def fee : ℝ := 1 / 8

private theorem fee_pos : 0 < fee := by norm_num [fee]

private theorem greedy_trade (s q : State) (k : ℝ) (hk : 0 < k) (hne : s ≠ q)
    (upper : ∀ w, pool.profit fee (k * q.1 ^ 2) w ≤ k * pool.profit 0 (q.1 ^ 2) w)
    (exactProfit : pool.profit fee (k * q.1 ^ 2) [trade s q] =
      k * pool.profit 0 (q.1 ^ 2) [trade s q]) :
    pool.greedy fee (k * q.1 ^ 2) s = trade s q := by
  have hp := mul_pos hk (sq_pos_of_pos q.2)
  have hopt := greedy_optimal laws frictionless efficient path_independent s fee _ fee_pos hp
  generalize pool.greedy fee (k * q.1 ^ 2) s = a at hopt ⊢
  have hvalue := hopt.2 [trade s q] (trade_legal s q)
  rw [exactProfit] at hvalue
  have hd := profit_gap s q [a] hopt.1
  have hend : pool.run s [a] = q := by
    by_contra h
    have hval : (pool.run s [a]).1 ≠ q.1 := fun he => h (Subtype.ext he)
    have hpos := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hval)) (pool.run s [a]).2
    have hlt : pool.profit 0 (q.1 ^ 2) [a] < pool.profit 0 (q.1 ^ 2) [trade s q] := by
      linarith
    exact (not_lt_of_ge hvalue) ((upper [a]).trans_lt (mul_lt_mul_of_pos_left hlt hk))
  cases a with
  | none => exact (hne hend).elim
  | some st =>
    obtain ⟨s', t⟩ := st
    have hsrc : s' = s := hopt.1.1
    change t = q at hend
    cases hsrc
    cases hend
    rfl

private theorem buy_greedy :
    pool.greedy fee (9 / 2) one = trade one two := by
  rw [show (9 / 2 : ℝ) = (1 + fee) * two.1 ^ 2 by norm_num [fee, two]]
  apply greedy_trade one two (1 + fee) (by norm_num [fee])
  · intro h
    have hv := congrArg Subtype.val h
    norm_num [one, two] at hv
  · intro w
    have hv := (neg_le_abs (pool.y w)).trans (abs_y_le_volume (L := pool) w)
    simp only [LiquidityPool.profit, zero_mul, sub_zero]
    nlinarith [mul_nonneg fee_pos.le (sub_nonneg.mpr hv)]
  · norm_num [LiquidityPool.profit, LiquidityPool.x, LiquidityPool.y, LiquidityPool.volume,
      pool, trade, one, two, fee]

private theorem sell_greedy :
    pool.greedy fee (7 / 8) two = trade two one := by
  rw [show (7 / 8 : ℝ) = (1 - fee) * one.1 ^ 2 by norm_num [fee, one]]
  apply greedy_trade two one (1 - fee) (by norm_num [fee])
  · intro h
    have hv := congrArg Subtype.val h
    norm_num [one, two] at hv
  · intro w
    have hv := (le_abs_self (pool.y w)).trans (abs_y_le_volume (L := pool) w)
    simp only [LiquidityPool.profit, zero_mul, sub_zero]
    nlinarith [mul_nonneg fee_pos.le (sub_nonneg.mpr hv)]
  · norm_num [LiquidityPool.profit, LiquidityPool.x, LiquidityPool.y, LiquidityPool.volume,
      pool, trade, one, two, fee]

private noncomputable def price : ℕ → ℝ
  | 0 => 1
  | 1 => 9 / 2
  | _ + 2 => 7 / 8

private noncomputable def competitor : ℕ → List Action
  | 0 => [trade one overshoot]
  | 1 => [trade overshoot one]
  | _ + 2 => []

private theorem price_pos (i : ℕ) : 0 < price i := by
  rcases i with _ | _ | i <;> norm_num [price]

private theorem competitor_state_zero : pool.states competitor 0 = one := rfl

private theorem competitor_state_one : pool.states competitor 1 = overshoot := rfl

private theorem competitor_returns (i : ℕ) : pool.states competitor (i + 2) = one := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change pool.run (pool.states competitor (i + 2)) [] = one
    rw [ih]
    rfl

private theorem competitor_legal (i : ℕ) :
    pool.legal (pool.states competitor i) (competitor i) := by
  rcases i with _ | _ | _
  · exact trade_legal one overshoot
  · exact trade_legal overshoot one
  · trivial

private theorem competitor_noArb (i : ℕ) :
    pool.NoArb fee (price (i + 1)) (pool.states competitor (i + 1)) := by
  cases i with
  | zero =>
    exact band_noArb overshoot fee (9 / 2) (overshoot.1 ^ 2) fee_pos.le (by norm_num)
      (sq_pos_of_pos overshoot.2) (noArb_at_square overshoot)
      (by norm_num [fee, overshoot]) (by norm_num [fee, overshoot])
  | succ i =>
    rw [show i + 1 + 1 = i + 2 by rfl, competitor_returns]
    exact band_noArb one fee (7 / 8) (one.1 ^ 2) fee_pos.le (by norm_num)
      (sq_pos_of_pos one.2) (noArb_at_square one)
      (by norm_num [fee, one]) (by norm_num [fee, one])

private theorem greedy_state_zero : pool.simpleState fee price 0 = one := rfl

private theorem greedy_state_one : pool.simpleState fee price 1 = two := by
  change pool.step one (pool.greedy fee (9 / 2) one) = two
  rw [buy_greedy]
  rfl

private theorem greedy_trade_zero : pool.simpleTrade fee price 0 = [trade one two] :=
  congrArg (fun a => [a]) buy_greedy

private theorem greedy_trade_one : pool.simpleTrade fee price 1 = [trade two one] := by
  change [pool.greedy fee (7 / 8) (pool.simpleState fee price 1)] = _
  rw [greedy_state_one, sell_greedy]

private theorem greedy_state_two : pool.simpleState fee price 2 = one := by
  change pool.step (pool.simpleState fee price 1)
    (pool.greedy fee (7 / 8) (pool.simpleState fee price 1)) = one
  rw [greedy_state_one, sell_greedy]
  rfl

private theorem greedy_legal (i : ℕ) :
    pool.legal (pool.states (pool.simpleTrade fee price) i) (pool.simpleTrade fee price i) := by
  rw [states_simple fee price]
  exact (greedy_optimal laws frictionless efficient path_independent _ fee _ fee_pos
    (price_pos (i + 1))).1

private theorem buy_profit :
    pool.profit fee (9 / 2) [trade one two] = (9 / 8 : ℝ) := by
  norm_num [LiquidityPool.profit, LiquidityPool.x, LiquidityPool.y, LiquidityPool.volume,
    pool, trade, one, two, fee]

-- A strictly profitable greedy trade and an explicit failure of the no-arbitrage predicate
-- outside the fee band.
example : 0 < pool.profit fee (9 / 2) [pool.greedy fee (9 / 2) one] := by
  rw [buy_greedy, buy_profit]
  norm_num

example : ¬ pool.NoArb fee (9 / 2) one := by
  intro h
  have hgain := h [trade one two] (trade_legal one two)
  rw [buy_profit] at hgain
  norm_num at hgain

example : pool.NoArb fee (9 / 2) two := by
  have h := greedy_noArb laws frictionless efficient path_independent one fee (9 / 2) fee_pos
    (by norm_num)
  rwa [buy_greedy] at h

example : 0 ≤ pool.profit fee (7 / 8) [pool.greedy fee (7 / 8) one] :=
  greedy_nonneg laws frictionless efficient path_independent one fee (7 / 8) fee_pos (by norm_num)

private theorem stock_eq (s : State) :
    pool.stock laws frictionless efficient s = 1 - 1 / s.1 := by
  have h := (potentials laws frictionless efficient path_independent one [trade one s]
    (trade_legal one s)).1
  change (1 / (1 : ℝ) - 1 / s.1) + 0 =
    pool.stock laws frictionless efficient s - pool.stock laws frictionless efficient
      pool.initial at h
  rw [(initial_potentials laws frictionless efficient path_independent).1, sub_zero] at h
  simpa using h.symm

private theorem greedy_pnl :
    pool.pnl fee price (pool.simpleTrade fee price) 2 = (25 / 16 : ℝ) := by
  simp only [LiquidityPool.pnl, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, greedy_trade_zero, greedy_trade_one]
  norm_num [price, LiquidityPool.profit, LiquidityPool.x, LiquidityPool.y, LiquidityPool.volume,
    pool, trade, one, two, fee]

private theorem competitor_pnl :
    pool.pnl fee price competitor 2 = (245 / 144 : ℝ) := by
  norm_num [LiquidityPool.pnl, Finset.sum_range_succ, competitor, price, LiquidityPool.profit,
    LiquidityPool.x, LiquidityPool.y, LiquidityPool.volume, pool, trade, one, overshoot, fee]

private theorem correction :
    (∑ i ∈ Finset.range 2,
      (pool.stock laws frictionless efficient (pool.simpleState fee price i) -
        pool.stock laws frictionless efficient (pool.states competitor i)) *
        (price (i + 1) - price i)) = (29 / 144 : ℝ) := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    greedy_state_zero, greedy_state_one, competitor_state_zero, competitor_state_one, stock_eq]
  norm_num [price, one, two, overshoot]

-- The corrected bound applies even though the competitor strictly out-earns greedy over two blocks.
example :
    pool.pnl fee price (pool.simpleTrade fee price) 2 < pool.pnl fee price competitor 2 ∧
    pool.pnl fee price competitor 2 ≤
      pool.pnl fee price (pool.simpleTrade fee price) 2 + (29 / 144 : ℝ) := by
  constructor
  · rw [greedy_pnl, competitor_pnl]
    norm_num
  · have h := pnl_comparison laws frictionless efficient path_independent fee price fee_pos
      price_pos competitor competitor_legal competitor_noArb 2
    simpa only [correction] using h

private theorem cash_eq (s : State) :
    pool.cash laws frictionless efficient s = 1 - s.1 := by
  have h := (potentials laws frictionless efficient path_independent one [trade one s]
    (trade_legal one s)).2
  change (1 - s.1) + 0 =
    pool.cash laws frictionless efficient s - pool.cash laws frictionless efficient
      pool.initial at h
  rw [(initial_potentials laws frictionless efficient path_independent).2, sub_zero] at h
  simpa using h.symm

-- After the first block, the competitor's extra volume exactly accounts for its cash gap.
example :
    pool.totalVolume (pool.simpleTrade fee price) 1 + (1 / 4 : ℝ) ≤
      pool.totalVolume competitor 1 := by
  have h := volume_comparison laws frictionless efficient path_independent fee price fee_pos
    price_pos competitor competitor_legal competitor_noArb 1
  have gap : |(1 - overshoot.1) - (1 - two.1)| = (1 / 4 : ℝ) := by
    norm_num [overshoot, two]
  simpa only [competitor_state_one, greedy_state_one, cash_eq, gap] using h

-- Both paths return to the initial state, so the terminal cash gap vanishes.
example :
    pool.totalVolume (pool.simpleTrade fee price) 2 ≤ pool.totalVolume competitor 2 := by
  have h := volume_comparison laws frictionless efficient path_independent fee price fee_pos
    price_pos competitor competitor_legal competitor_noArb 2
  simpa only [competitor_returns 0, greedy_state_two, sub_self, abs_zero, add_zero] using h

private theorem pnl_account_closed (w : ℕ → List Action)
    (hw : ∀ i, pool.legal (pool.states w i) (w i)) (hend : pool.states w 2 = pool.initial) :
    pool.pnl fee price w 2 =
      -fee * pool.totalVolume w 2 -
        ∑ i ∈ Finset.range 2,
          pool.stock laws frictionless efficient (pool.states w i) * (price (i + 1) - price i) := by
  obtain ⟨hx, hy⟩ := initial_potentials laws frictionless efficient path_independent
  simpa [hend, hx, hy, neg_mul] using
    pnl_account laws frictionless efficient path_independent fee price w hw 2

-- Accounting on both closed paths checks that terminal marked value vanishes.
example :
    let greedyWords := pool.simpleTrade fee price
    pool.pnl fee price competitor 2 - pool.pnl fee price greedyWords 2 =
      fee * (pool.totalVolume greedyWords 2 - pool.totalVolume competitor 2) + 29 / 144 := by
  intro greedyWords
  have hreturn : pool.states greedyWords 2 = pool.initial := by
    rw [show greedyWords = pool.simpleTrade fee price from rfl, states_simple, greedy_state_two]
    rfl
  rw [pnl_account_closed competitor competitor_legal (competitor_returns 0),
    pnl_account_closed greedyWords greedy_legal hreturn]
  have h := correction
  simp only [show pool.simpleState fee price = pool.states greedyWords from
    (states_simple fee price).symm, sub_mul, Finset.sum_sub_distrib] at h
  linarith

end LiquidityPoolTest
