/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Order.FixedCharge.Exchange
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Deterministic uncapacitated inventory: periods, traces and lots

All lists of periods and executed actions are chronological. An action stores the
quantity ordered and the stock left after the period's demand. Orders arrive immediately;
stock and order quantities cannot be negative. A setup is charged exactly on positive
orders, and holding cost is charged on outgoing stock, including the last period.
-/

@[expose] public section
namespace Cslib.Algorithms.Lean.LotSizing

/-- **One original period, in demand, setup, unit purchase, holding-rate order.**

Source: ATLAS economics roadmap, `dynamic-lot-sizing/wagner-whitin-recursion.md`. -/
structure Period (K : Type*) where
  /-- **Demand due in this period.**

Source: finite-horizon inventory model. -/
  demand : K
  /-- **Fixed charge if a positive quantity is ordered.**

Source: fixed-charge convention of the inventory model. -/
  setup : K
  /-- **Purchase price per unit ordered in this period.**

Source: time-dependent linear purchase term. -/
  price : K
  /-- **Charge per unit of end-of-period stock.**

Source: time-dependent linear holding term. -/
  hold : K
  deriving Repr, DecidableEq

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

-- The proofs do not need an ordering or a non-speculation condition on purchase prices.
/-- **Admissible period data.** `Good p` holds when the demand, setup and holding rate of `p` are
nonnegative.

Source: assumptions in the ATLAS Wagner–Whitin roadmap statement. -/
def Good (p : Period K) := 0 ≤ p.demand ∧ 0 ≤ p.setup ∧ 0 ≤ p.hold

/-- **Literal one-period bill**, including the setup only on a positive order.

Source: finite-horizon fixed-setup purchase and end-stock cost. -/
def charge (p : Period K) (q z : K) := FixedCharge.fee p.setup q + p.price*q + p.hold*z

/-- **A chronological feasible execution from a given initial stock.** Each appended
period preserves stock balance and has nonnegative orders and outgoing stock. With
`strict = true`, every positive order must enter at zero inventory. The final index is
the sum of the literal period charges, not an auxiliary block objective.

Source: physical inventory balance of the ATLAS lot-sizing roadmap. -/
inductive Run (strict : Bool) (initial : K) : List (Period K) → List (K × K) → K → K → Prop where
  /-- **No elapsed periods: unchanged stock and zero cost.**

Source: empty execution boundary. -/
  | nil : Run strict initial [] [] initial 0
  /-- **Append an actual order and its resulting inventory.**

Source: stock conservation and fixed-charge accounting. -/
  | snoc {ps acts t C} {p : Period K} {q z : K} (past : Run strict initial ps acts t C)
      (order : 0 ≤ q) (stock : 0 ≤ z) (balance : t + q = p.demand + z)
      (rule : strict = true → t = 0 ∨ q = 0) :
      Run strict initial (ps++[p]) (acts++[(q,z)]) z (C+charge p q z)

omit [IsStrictOrderedRing K] in
/-- **Concatenating two physical executions adds their costs** when the intermediate
inventory agrees. The zero-inventory rule is preserved if imposed on both.

Source: induction on the appended execution. -/
theorem Run.append {b : Bool} {i : K} {ps a t C ds u z D} (h : Run b i ps a t C)
    (g : Run b t ds u z D) : Run b i (ps++ds) (a++u) z (C+D) := by
  induction g with
  | nil => simpa using h
  | snoc _ q stock bal rule ih => simpa [List.append_assoc,add_assoc] using ih.snoc q stock bal rule

omit [IsStrictOrderedRing K] in
/-- **Forgetting zero-inventory ordering gives an ordinary feasible execution.**

Source: weakening the ordering restriction only. -/
theorem Run.feasible {i : K} {ps a t C} (h : Run true i ps a t C) : Run false i ps a t C := by
  induction h with
  | nil => exact .nil
  | snoc _ q z bal _ ih => exact .snoc ih q z bal (by simp)

/-- **Total demand of a chronological segment.**

Source: uncapacitated purchase for a contiguous run of periods. -/
def need (ps : List (Period K)) := (ps.map Period.demand).sum

/-- **Holding bill of an order covering a whole segment and a final surplus `z`.**
After the current demand, the remaining inventory is the demand of the tail plus `z`.

Source: end-of-period holding cost, summed over successive periods. -/
def carry : List (Period K) → K → K
  | [],_ => 0
  | p::ps,z => p.hold*(need ps+z) + carry ps z

/-- **One nonempty lot**, with its purchase period and the subsequent periods it serves.

Source: interval blocks of the Wagner–Whitin recurrence. -/
structure Lot (K : Type*) where
  /-- **Original period of purchase.**

Source: first row in the block. -/
  first : Period K
  /-- **Chronological rows served afterward without further purchase.**

Source: remaining rows in the same lot. -/
  later : List (Period K)
  deriving Repr, DecidableEq

/-- **Chronological periods of a nonempty lot.**

Source: interval representation. -/
abbrev Lot.rows (b : Lot K) := b.first :: b.later

/-- **Cost of the lot with prescribed surplus carried out of its last period.** The
surplus is for the exchange proof; the ordinary lot cost uses zero surplus.

Source: single-setup block cost from the physical purchase and inventory bills. -/
def Lot.bill (b : Lot K) (z : K) :=
  FixedCharge.fee b.first.setup (need b.rows+z) + b.first.price*(need b.rows+z) + carry b.rows z

/-- **Effective cost of another unit carried all the way through this lot.**

Source: purchase at its first period plus holding in every period of the lot. -/
def Lot.rate (b : Lot K) := b.first.price + (b.rows.map Period.hold).sum

end Cslib.Algorithms.Lean.LotSizing
