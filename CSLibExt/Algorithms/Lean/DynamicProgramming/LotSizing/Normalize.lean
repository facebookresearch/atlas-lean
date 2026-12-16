/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.LotSizing.Exchange
import Mathlib.Tactic.Linarith

/-!
# Constructing zero-inventory traces and normalizing arbitrary plans

Store a segmentation last-lot first so that appending one period touches just its last
lot. The reconstructed execution itself is in chronological order. For the induction,
preserve the competitor's terminal inventory even when it is positive; only the final
optimization specializes it to zero. This prevents a prefix from being mistaken for a
complete zero-terminal-stock instance.
-/

@[expose] public section
namespace Cslib.Algorithms.Lean.LotSizing
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Underlying original horizon of a last-lot-first segmentation.** Every block is
nonempty; periods within each block are always chronological.

Source: chronological reconstruction of the lot-sizing interval blocks. -/
def horizon : List (Lot K) → List (Period K)
  | [] => []
  | b::bs => horizon bs ++ b.rows

/-- **Total bill of a segmentation**, with zero stock at every internal lot boundary
and the specified stock at the final boundary.

Source: summation of interval costs in the Wagner–Whitin recurrence. -/
def value : List (Lot K) → K → K
  | [],_ => 0
  | b::bs,z => value bs 0 + b.bill z

/-- **No-order actions in the tail of a lot.** The second coordinate is end-of-period
inventory; `z` is the stock to preserve at the very end.

Source: depletion of the quantity purchased at the lot's first period. -/
def deplete : List (Period K) → K → List (K × K)
  | [],_ => []
  | _::ps,z => (0,need ps+z)::deplete ps z

/-- **Original-period (order quantity, end inventory) pairs for one lot.** In
particular, if its total demand and surplus are zero, it places no order at all.

Source: direct order and inventory reconstruction. -/
def Lot.actions (b : Lot K) (z : K) :=
  (need b.rows+z,need b.later+z)::deplete b.later z

/-- **Chronological actions of the whole segmented plan.** The first coordinate of
each pair is the actual quantity to buy, not just a segment-start flag.

Source: concatenation of the reconstructed lots here. -/
def actions : List (Lot K) → K → List (K × K)
  | [],_ => []
  | b::bs,z => actions bs 0 ++ b.actions z

omit [IsStrictOrderedRing K] in
private theorem single {strict : Bool} {p : Period K} {t q z : K} (hq : 0 ≤ q) (hz : 0 ≤ z)
    (bal : t + q = p.demand + z) (rule : strict = true → t = 0 ∨ q = 0) :
    Run strict t [p] [(q,z)] z (charge p q z) := by
  simpa using (Run.nil (strict := strict) (initial := t)).snoc hq hz bal rule

private theorem deplete_run (ps : List (Period K)) (z : K) (hz : 0 ≤ z) (ok : ∀ p ∈ ps, Good p) :
    Run true (need ps+z) ps (deplete ps z) z (carry ps z) := by
  induction ps with
  | nil => simpa [need,deplete,carry] using (Run.nil (strict := true) (initial := z))
  | cons p ps ih =>
    have tail := fun x (h : x ∈ ps) => ok x (.tail _ h)
    have step := single (strict := true) (p := p) (t := need (p::ps)+z) (q := 0) le_rfl
      (add_nonneg (need_nonneg tail) hz) (by simp [need,add_assoc]) (fun _ => .inr rfl)
    simpa [deplete,carry,charge,FixedCharge.fee] using step.append (ih tail)

/-- **A whole lot is a feasible run obeying the zero-inventory rule.** If `0 ≤ z` and every period
of the lot `b` satisfies `Good`, then `b.actions z` is a run on the periods of `b` that starts with
zero stock, ends with stock `z`, costs `b.bill z`, and orders positively only on entering with zero
stock.

Source: direct replay of the single purchase and subsequent inventory depletion. -/
theorem Lot.run (b : Lot K) (z : K) (hz : 0 ≤ z) (ok : ∀ p ∈ b.rows, Good p) :
    Run true 0 b.rows (b.actions z) z (b.bill z) := by
  have tail := fun x (h : x ∈ b.later) => ok x (.tail _ h)
  have first := single (strict := true) (p := b.first) (t := 0) (q := need b.rows+z)
    (add_nonneg (need_nonneg ok) hz) (add_nonneg (need_nonneg tail) hz)
    (by simp [Lot.rows,need,add_assoc]) (fun _ => .inl rfl)
  simpa [Lot.actions,Lot.rows,Lot.bill,carry,charge,add_assoc] using
    first.append (deplete_run _ _ hz tail)

/-- **Every segmentation with zero terminal stock executes its stated actions and cost.** If every
period of `horizon bs` satisfies `Good`, then `actions bs 0` is a run on `horizon bs` that starts
and ends with zero stock, costs `value bs 0`, and enters every positive purchase at zero inventory.

Source: concatenating the checked physical lot executions. -/
theorem blocks_run (bs : List (Lot K)) (ok : ∀ p ∈ horizon bs, Good p) :
    Run true 0 (horizon bs) (actions bs 0) 0 (value bs 0) := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    exact (ih (fun p m => ok p (List.mem_append_left _ m))).append
      (b.run 0 le_rfl (fun p m => ok p (List.mem_append_right _ m)))

-- At each step either shift the entire latest order backward or move the carried stock forward into
-- that order; all completed inter-lot boundaries have zero stock.
/-- **Exchange normalization for every feasible physical execution.** If every period of `ps`
satisfies `Good` and some run on `ps` starts with zero stock, ends with stock `z` and costs `C`,
then there is a segmentation `bs` with `horizon bs = ps`, with `z = 0` when `bs` is empty, and
`value bs z ≤ C`.

Source: the zero-inventory exchange argument for the ATLAS dynamic lot-sizing
roadmap, proved by induction using `exchange_boundary`. -/
theorem normalize {ps : List (Period K)} {orders z C} (run : Run false 0 ps orders z C)
    (ok : ∀ p ∈ ps, Good p) : ∃ bs, horizon bs = ps ∧ (bs = [] → z = 0) ∧ value bs z ≤ C := by
  induction run with
  | nil => exact ⟨[],rfl,fun _ => rfl,le_rfl⟩
  | @snoc ps os t C p q z past hq hz bal _ ih =>
    have old := fun x (m : x ∈ ps) => ok x (List.mem_append_left _ m)
    have new := ok p (List.mem_append_right _ (List.mem_cons_self ..))
    obtain ⟨bs,cover,boundary,lower⟩ := ih old
    cases bs with
    | nil =>
      obtain rfl := boundary rfl; have eq : q = p.demand+z := by simpa using bal
      refine ⟨[⟨p,[]⟩],by simp_all [horizon,Lot.rows],by simp,?_⟩
      simpa [value,bill_one,← eq] using add_le_add_right lower (charge p q z)
    | cons b bs =>
      have data (x) (m : x ∈ b.rows) := old x (cover ▸ List.mem_append_right _ m)
      have nonneg : 0 ≤ t := by cases past with | nil => exact le_rfl | snoc _ _ h _ _ => exact h
      rcases exchange_boundary b p data new nonneg hq bal with merge|split
      · refine ⟨b.grow p::bs,?_,by simp,?_⟩
        · change horizon bs ++ (b.rows++[p]) = ps++[p]; rw [← List.append_assoc,← cover]; rfl
        · change value bs 0 + b.bill t ≤ C at lower
          change value bs 0 + (b.grow p).bill z ≤ _; linarith
      · refine ⟨⟨p,[]⟩::b::bs,?_,by simp,?_⟩
        · change horizon (b::bs) ++ [p] = ps++[p]; rw [cover]
        · change value bs 0 + b.bill t ≤ C at lower
          change value bs 0 + b.bill 0 + (Lot.mk p []).bill z ≤ _; linarith

end Cslib.Algorithms.Lean.LotSizing
