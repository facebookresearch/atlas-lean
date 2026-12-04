/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
/-!
# Deterministic liquidity pools
A two-asset liquidity pool specifies states, legal trades and trader payoffs. It develops
the no-arbitrage price band for a proportional fee, the optimality of greedy trades,
and deterministic volume and profit-and-loss comparisons over a finite sequence of blocks.
The model and proofs come from the Formal-Math repository's formalization of Alan Guo's paper
*Invariance properties of maximal extractable value* (arXiv:2304.11010),
`FormalizedPapers/Probability/Guo2023/MEVInvariance/Basic.lean` and
`FormalizedPapers/Probability/Guo2023/MEVInvariance/Main.lean`.
-/
@[expose] public section
open scoped BigOperators
/-- A two-asset liquidity pool with states `S`, atomic actions `A`, transition `step` (τ),
admissibility `legal s w` of a sequence of actions (`w ∈ A_s` for the composite action), the payoff
`(dx, dy)` of an atomic action (π), the initial state `s₀` and the null action `⊥`. Composite
actions are lists, so composition is associative and payoffs add. For state-dependent payoffs,
use an atomic action that records its source and destination states. The payoff functions
`dx` and `dy` can then read those states from the action, and `legal` checks that the source
matches the current state. -/
structure LiquidityPool (S A : Type*) where
  /-- The initial state `s₀`. -/
  initial : S
  /-- The null action `⊥`. -/
  null : A
  /-- The state transition `τ`. -/
  step : S → A → S
  /-- Admissibility of a sequence of actions at a state. -/
  legal : S → List A → Prop
  /-- The `Δx` component of the payoff `π` of an atomic action. -/
  dx : A → ℝ
  /-- The `Δy` component of the payoff `π` of an atomic action. -/
  dy : A → ℝ
namespace LiquidityPool
/-- The state after executing the sequence `w` from `s`. -/
def run {S A : Type*} (L : LiquidityPool S A) (s : S) (w : List A) : S :=
  w.foldl L.step s
/-- The `Δx` payoff of a sequence of actions. -/
def x {S A : Type*} (L : LiquidityPool S A) (w : List A) : ℝ :=
  (w.map L.dx).sum
/-- The `Δy` payoff of a sequence of actions. -/
def y {S A : Type*} (L : LiquidityPool S A) (w : List A) : ℝ :=
  (w.map L.dy).sum
/-- The volume `|a|` (source definition of volume): the sum of `|Δy|` over the atomic actions. -/
def volume {S A : Type*} (L : LiquidityPool S A) (w : List A) : ℝ :=
  (w.map (fun a => |L.dy a|)).sum
/-- The trader's value `Δx·p + Δy − φ|a|` of a sequence at external price `p` in the pool with fee
`φ` relative to `L` (source definition of a pool with fees). -/
def profit {S A : Type*} (L : LiquidityPool S A) (φ p : ℝ) (w : List A) : ℝ :=
  L.x w * p + L.y w - φ * L.volume w
/-- No-arbitrage state relative to price `p` (with fee `φ`): every admissible sequence has
non-positive value. -/
def NoArb {S A : Type*} (L : LiquidityPool S A) (φ p : ℝ) (s : S) : Prop :=
  ∀ w, L.legal s w → L.profit φ p w ≤ 0
/-- The liquidity pool axioms (source assumption): null action, composition of admissible actions,
and the zero-fee optimal action axiom for every positive price. -/
def Laws {S A : Type*} (L : LiquidityPool S A) : Prop :=
  (∀ s, L.legal s []) ∧
  (∀ s, L.legal s [L.null]) ∧
  (∀ s, L.step s L.null = s) ∧ L.dx L.null = 0 ∧ L.dy L.null = 0 ∧
  (∀ s a b, L.legal s a → L.legal (L.run s a) b → L.legal s (a ++ b)) ∧
  (∀ s p, 0 < p → ∃ a, L.legal s [a] ∧
    ∀ w, L.legal s w → L.profit 0 p w ≤ L.profit 0 p [a])
/-- Frictionless pool: for every positive price there is a unique no-arbitrage state. -/
def Frictionless {S A : Type*} (L : LiquidityPool S A) : Prop :=
  ∀ p : ℝ, 0 < p → ∃! s, L.NoArb 0 p s
/-- Efficient pool: every state is a no-arbitrage state for some positive price. -/
def Efficient {S A : Type*} (L : LiquidityPool S A) : Prop :=
  ∀ s, ∃ p : ℝ, 0 < p ∧ L.NoArb 0 p s
/-- In a path-independent pool, admissible sequences between the same two states have the same
payoff. -/
def PathIndependent {S A : Type*} (L : LiquidityPool S A) : Prop :=
  ∀ s a b, L.legal s a → L.legal s b → L.run s a = L.run s b →
    L.x a = L.x b ∧ L.y a = L.y b
/-- `a` is an optimal atomic action at state `s` and price `p` with fee `φ`. -/
def Optimal {S A : Type*} (L : LiquidityPool S A) (φ p : ℝ) (s : S) (a : A) : Prop :=
  L.legal s [a] ∧ ∀ w, L.legal s w → L.profit φ p w ≤ L.profit φ p [a]
/-- A chosen optimal action at state `s` and price `p` with fee `φ`. The result is the null action
if no optimal atomic action exists. -/
noncomputable def greedy {S A : Type*} (L : LiquidityPool S A) (φ p : ℝ) (s : S) : A := by
  classical
  exact if h : ∃ a, L.Optimal φ p s a then Classical.choose h else L.null
/-- The total value of the trades `W 0, …, W (n-1)` of the first `n` blocks, block `i`
valued at its block price `P (i + 1)`. -/
def pnl {S A : Type*} (L : LiquidityPool S A) (φ : ℝ) (P : ℕ → ℝ)
    (W : ℕ → List A) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, L.profit φ (P (i + 1)) (W i)
/-- The sequence of states reached by taking the greedy action each block. -/
noncomputable def simpleState {S A : Type*} (L : LiquidityPool S A) (φ : ℝ) (P : ℕ → ℝ) : ℕ → S
  | 0 => L.initial
  | n + 1 => L.step (L.simpleState φ P n) (L.greedy φ (P (n + 1)) (L.simpleState φ P n))
/-- The singleton greedy trade at block index `n`, valued at price `P (n + 1)`. -/
noncomputable def simpleTrade {S A : Type*} (L : LiquidityPool S A) (φ : ℝ)
    (P : ℕ → ℝ) (n : ℕ) : List A :=
  [L.greedy φ (P (n + 1)) (L.simpleState φ P n)]
/-- A sequence containing an action distinct from the designated null action. -/
def NonNull {S A : Type*} (L : LiquidityPool S A) (w : List A) : Prop :=
  ∃ a ∈ w, a ≠ L.null
/-- Some admissible sequence contains an action distinct from the designated null action. -/
def Tradable {S A : Type*} (L : LiquidityPool S A) : Prop :=
  ∃ s w, L.legal s w ∧ L.NonNull w
/-- The pool states generated by the block trades, starting at `initial`. Every block's
trade is applied with `run`. -/
def states {S A : Type*} (L : LiquidityPool S A) (W : ℕ → List A) : ℕ → S
  | 0 => L.initial
  | n + 1 => L.run (L.states W n) (W n)
/-- The total volume of the first `n` blocks. -/
def totalVolume {S A : Type*} (L : LiquidityPool S A) (W : ℕ → List A) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, L.volume (W i)
end LiquidityPool
end
public section
namespace LiquidityPool
private lemma path_on_legal {S A : Type*} {L : LiquidityPool S A}
    (hI : L.PathIndependent) (s : S) (a b : List A)
    (ha : L.legal s a) (hb : L.legal s b) (he : L.run s a = L.run s b) :
    L.x a = L.x b ∧ L.y a = L.y b := hI s a b ha hb he
@[simp] private lemma run_nil {S A : Type*} {L : LiquidityPool S A} (s : S) : L.run s [] = s := rfl
@[simp] private lemma run_singleton {S A : Type*} {L : LiquidityPool S A}
    (s : S) (a : A) : L.run s [a] = L.step s a := rfl
@[simp] private lemma run_append {S A : Type*} {L : LiquidityPool S A} (s : S) (a b : List A) :
    L.run s (a ++ b) = L.run (L.run s a) b := List.foldl_append
@[simp] private lemma x_nil {S A : Type*} {L : LiquidityPool S A} : L.x [] = 0 := rfl
@[simp] private lemma y_nil {S A : Type*} {L : LiquidityPool S A} : L.y [] = 0 := rfl
@[simp] private lemma volume_nil {S A : Type*} {L : LiquidityPool S A} : L.volume [] = 0 := rfl
@[simp] private lemma x_singleton {S A : Type*} {L : LiquidityPool S A}
    (a : A) : L.x [a] = L.dx a := by simp [x]
@[simp] private lemma y_singleton {S A : Type*} {L : LiquidityPool S A}
    (a : A) : L.y [a] = L.dy a := by simp [y]
@[simp] private lemma volume_singleton {S A : Type*} {L : LiquidityPool S A}
    (a : A) : L.volume [a] = |L.dy a| := by simp [volume]
@[simp] private lemma x_append {S A : Type*} {L : LiquidityPool S A}
    (a b : List A) : L.x (a ++ b) = L.x a + L.x b := by
  simp [x]
@[simp] private lemma y_append {S A : Type*} {L : LiquidityPool S A}
    (a b : List A) : L.y (a ++ b) = L.y a + L.y b := by
  simp [y]
@[simp] private lemma volume_append {S A : Type*} {L : LiquidityPool S A} (a b : List A) :
    L.volume (a ++ b) = L.volume a + L.volume b := by simp [volume]
@[simp] private lemma profit_nil {S A : Type*} {L : LiquidityPool S A}
    (φ p : ℝ) : L.profit φ p [] = 0 := by simp [profit]
private lemma profit_append {S A : Type*} {L : LiquidityPool S A} (φ p : ℝ) (a b : List A) :
    L.profit φ p (a ++ b) = L.profit φ p a + L.profit φ p b := by
  simp only [profit, x_append, y_append, volume_append]
  ring
/-- The magnitude of the net numéraire payoff is at most the trade volume. -/
theorem abs_y_le_volume {S A : Type*} {L : LiquidityPool S A}
    (w : List A) : |L.y w| ≤ L.volume w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    change |L.dy a + L.y w| ≤ |L.dy a| + L.volume w
    exact (abs_add_le _ _).trans (add_le_add_right ih _)
private lemma volume_nonneg {S A : Type*} {L : LiquidityPool S A} (w : List A) : 0 ≤ L.volume w :=
  (abs_nonneg _).trans (abs_y_le_volume w)
private lemma optimal_noArb {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (s : S) (φ p : ℝ) (a : A)
    (ha : L.legal s [a])
    (hopt : ∀ w, L.legal s w → L.profit φ p w ≤ L.profit φ p [a]) :
    L.NoArb φ p (L.step s a) := by
  intro w hw
  have hh := hopt ([a] ++ w) (hL.2.2.2.2.2.1 s [a] w ha hw)
  rw [profit_append] at hh
  linarith
private lemma reachable {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (s t : S) :
    ∃ a, L.legal s [a] ∧ L.step s a = t := by
  obtain ⟨p, hp, ht⟩ := hE t
  obtain ⟨a, ha, ho⟩ := hL.2.2.2.2.2.2 s p hp
  obtain ⟨_, _, huniq⟩ := hF p hp
  exact ⟨a, ha, (huniq _ (optimal_noArb hL s 0 p a ha ho)).trans (huniq t ht).symm⟩
/-- An admissible atomic action connecting two states. -/
private noncomputable def route {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient)
    (s t : S) : A := Classical.choose (reachable hL hF hE s t)
private lemma route_legal {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (s t : S) :
    L.legal s [route hL hF hE s t] :=
  (Classical.choose_spec (reachable hL hF hE s t)).1
private lemma route_step {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (s t : S) :
    L.step s (route hL hF hE s t) = t :=
  (Classical.choose_spec (reachable hL hF hE s t)).2
/-- The stock potential of a state is the trader's risky-asset payoff along a chosen trade
from the initial state to that state. -/
noncomputable def stock {S A : Type*} (L : LiquidityPool S A)
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient)
    (s : S) : ℝ := L.dx (route hL hF hE L.initial s)
/-- The cash potential of a state is the trader's numéraire payoff along a chosen trade
from the initial state to that state. -/
noncomputable def cash {S A : Type*} (L : LiquidityPool S A)
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient)
    (s : S) : ℝ := L.dy (route hL hF hE L.initial s)
/-- For a lawful, frictionless, efficient and path-independent pool, the payoff of an
admissible sequence is the change in the stock and cash potentials. -/
theorem potentials {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient)
    (hI : L.PathIndependent) (s : S) (w : List A) (hw : L.legal s w) :
    L.x w = L.stock hL hF hE (L.run s w) - L.stock hL hF hE s ∧
    L.y w = L.cash hL hF hE (L.run s w) - L.cash hL hF hE s := by
  have h := path_on_legal hI L.initial ([route hL hF hE L.initial s] ++ w)
    [route hL hF hE L.initial (L.run s w)]
    (hL.2.2.2.2.2.1 _ _ _ (route_legal hL hF hE _ _)
      (by simpa only [run_singleton, route_step] using hw))
    (route_legal hL hF hE _ _) (by simp only [run_append, run_singleton, route_step])
  simp only [x_append, y_append, x_singleton, y_singleton] at h
  change L.x w = _ - _ ∧ L.y w = _ - _
  exact ⟨by unfold stock; linarith [h.1], by unfold cash; linarith [h.2]⟩
/-- For a lawful, frictionless, efficient and path-independent pool, both state
potentials are zero at the initial state. -/
theorem initial_potentials {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    : L.stock hL hF hE L.initial = 0 ∧ L.cash hL hF hE L.initial = 0 := by
  have h := path_on_legal hI L.initial [route hL hF hE L.initial L.initial] []
    (route_legal hL hF hE _ _) (hL.1 _) (by simp [route_step])
  simpa [stock, cash] using h
private lemma route_payoff {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent) (s t : S) :
    L.dx (route hL hF hE s t) = L.stock hL hF hE t - L.stock hL hF hE s ∧
    L.dy (route hL hF hE s t) = L.cash hL hF hE t - L.cash hL hF hE s := by
  simpa only [run_singleton, route_step, x_singleton, y_singleton] using
    potentials hL hF hE hI s [route hL hF hE s t] (route_legal hL hF hE s t)
private lemma tangent {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (s t : S) (p : ℝ) (hs : L.NoArb 0 p s) :
    (L.stock hL hF hE t - L.stock hL hF hE s) * p +
      (L.cash hL hF hE t - L.cash hL hF hE s) ≤ 0 := by
  have h := hs [route hL hF hE s t] (route_legal hL hF hE s t)
  simpa only [profit, zero_mul, sub_zero, x_singleton, y_singleton,
    (route_payoff hL hF hE hI s t).1, (route_payoff hL hF hE hI s t).2] using h
private lemma tangent_strict {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (s t : S) (p : ℝ) (hp : 0 < p)
    (hs : L.NoArb 0 p s) (hne : t ≠ s) :
    (L.stock hL hF hE t - L.stock hL hF hE s) * p +
      (L.cash hL hF hE t - L.cash hL hF hE s) < 0 := by
  refine lt_of_le_of_ne (tangent hL hF hE hI s t p hs) ?_
  intro he
  have ht : L.NoArb 0 p t := by
    intro w hw
    have hx := potentials hL hF hE hI t w hw
    have hh := tangent hL hF hE hI s (L.run t w) p hs
    simp only [profit, zero_mul, sub_zero]
    rw [hx.1, hx.2]
    nlinarith
  obtain ⟨_, _, hun⟩ := hF p hp
  exact hne ((hun t ht).trans (hun s hs).symm)
private lemma stock_le_iff_cash_le {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (s t : S) :
    L.stock hL hF hE s ≤ L.stock hL hF hE t ↔ L.cash hL hF hE t ≤ L.cash hL hF hE s := by
  obtain ⟨p, hp, hs⟩ := hE s
  obtain ⟨q, hq, ht⟩ := hE t
  have ha := tangent hL hF hE hI s t p hs
  have hb := tangent hL hF hE hI t s q ht
  constructor <;> intro h <;> nlinarith
private lemma stock_mono_price {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (s t : S) (p q : ℝ) (hp : 0 < p) (_hq : 0 < q)
    (hs : L.NoArb 0 p s) (ht : L.NoArb 0 q t) (hpq : p ≤ q) :
    L.stock hL hF hE s ≤ L.stock hL hF hE t := by
  by_cases he : p = q
  · obtain ⟨_, _, hun⟩ := hF p hp
    have : s = t := (hun s hs).trans (hun t (he ▸ ht)).symm
    exact (congrArg (L.stock hL hF hE) this).le
  · have ha := tangent hL hF hE hI s t p hs
    have hb := tangent hL hF hE hI t s q ht
    have : p < q := lt_of_le_of_ne hpq he
    nlinarith
/-- The unique no-arbitrage state of the underlying pool at a positive price. -/
private noncomputable def eqState {S A : Type*} {L : LiquidityPool S A}
    (hF : L.Frictionless) (p : {p : ℝ // 0 < p}) : S :=
  Classical.choose (hF p p.property)
private lemma eqState_noArb {S A : Type*} {L : LiquidityPool S A}
    (hF : L.Frictionless) (p : {p : ℝ // 0 < p}) : L.NoArb 0 p (eqState hF p) :=
  (Classical.choose_spec (hF p p.property)).1
/-- For positive prices `p` and `q`, a zero-fee no-arbitrage state at price `q`
remains a no-arbitrage state for a nonnegative fee `φ` when the external price lies
between `(1 - φ) * q` and `(1 + φ) * q`. -/
theorem band_noArb {S A : Type*} {L : LiquidityPool S A}
    (s : S) (φ p q : ℝ) (hφ : 0 ≤ φ) (hp : 0 < p) (hq : 0 < q)
    (hs : L.NoArb 0 q s) (hl : (1 - φ) * q ≤ p) (hu : p ≤ (1 + φ) * q) :
    L.NoArb φ p s := by
  intro w hw
  have h := hs w hw
  simp only [profit, zero_mul, sub_zero] at h
  have hv := abs_y_le_volume (L := L) w
  have hpos := volume_nonneg (L := L) w
  have hy2 : L.y w ≤ L.volume w := (le_abs_self _).trans hv
  unfold profit
  by_cases hx : 0 ≤ L.x w
  · have hxp := mul_le_mul_of_nonneg_left hu hx
    have hy : L.y w ≤ 0 := by nlinarith
    nlinarith [mul_nonneg hφ (sub_nonneg.mpr (neg_le_abs (L.y w) |>.trans hv))]
  · have hxp := mul_le_mul_of_nonpos_left hl (le_of_not_ge hx)
    by_cases hy : 0 ≤ L.y w
    · nlinarith [mul_nonneg hφ (sub_nonneg.mpr hy2)]
    · have : L.x w * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) hp.le
      nlinarith [mul_nonneg hφ hpos]
private lemma profit_bound_plus {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (s : S) (w : List A) (φ p : ℝ) (hφ : 0 ≤ φ)
    (hw : L.legal s w) :
    L.profit φ p w ≤ (L.stock hL hF hE (L.run s w) - L.stock hL hF hE s) * p +
      (1 + φ) * (L.cash hL hF hE (L.run s w) - L.cash hL hF hE s) := by
  obtain ⟨hx, hy⟩ := potentials hL hF hE hI s w hw
  have hv := (neg_le_abs (L.y w)).trans (abs_y_le_volume (L := L) w)
  unfold profit
  rw [← hx, ← hy]
  nlinarith
private lemma profit_bound_minus {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (s : S) (w : List A) (φ p : ℝ) (hφ : 0 ≤ φ)
    (hw : L.legal s w) :
    L.profit φ p w ≤ (L.stock hL hF hE (L.run s w) - L.stock hL hF hE s) * p +
      (1 - φ) * (L.cash hL hF hE (L.run s w) - L.cash hL hF hE s) := by
  obtain ⟨hx, hy⟩ := potentials hL hF hE hI s w hw
  have hv := (le_abs_self (L.y w)).trans (abs_y_le_volume (L := L) w)
  unfold profit
  rw [← hx, ← hy]
  nlinarith
private lemma route_profit {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (s t : S) (φ p : ℝ) :
    L.profit φ p [route hL hF hE s t] =
      (L.stock hL hF hE t - L.stock hL hF hE s) * p +
      (L.cash hL hF hE t - L.cash hL hF hE s) - φ * |L.cash hL hF hE t - L.cash hL hF hE s| := by
  simp only [profit, x_singleton, y_singleton, volume_singleton,
    (route_payoff hL hF hE hI s t).1, (route_payoff hL hF hE hI s t).2]
private lemma optimal_buy {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (s b : S) (φ p q : ℝ) (hφ : 0 < φ) (hq : 0 < q)
    (hpq : p = (1 + φ) * q) (hb : L.NoArb 0 q b) (hxb : L.stock hL hF hE s ≤ L.stock hL hF hE b) :
    L.Optimal φ p s (route hL hF hE s b) ∧
    ∀ a, L.Optimal φ p s a → L.step s a = b := by
  have hyb := (stock_le_iff_cash_le hL hF hE hI s b).mp hxb
  have he : L.profit φ p [route hL hF hE s b] =
      (L.stock hL hF hE b - L.stock hL hF hE s) * p +
      (1 + φ) * (L.cash hL hF hE b - L.cash hL hF hE s) := by
    rw [route_profit hL hF hE hI, abs_of_nonpos (sub_nonpos.mpr hyb)]
    ring
  have hbnd (w : List A) (hw : L.legal s w) :=
    profit_bound_plus hL hF hE hI s w φ p hφ.le hw
  have hop : L.Optimal φ p s (route hL hF hE s b) := by
    refine ⟨route_legal hL hF hE s b, fun w hw => ?_⟩
    have ht := tangent hL hF hE hI b (L.run s w) q hb
    have hmul := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 + φ by linarith) ht
    rw [he, hpq]
    have hh := hbnd w hw
    rw [hpq] at hh
    nlinarith
  refine ⟨hop, fun a ha => ?_⟩
  by_contra hn
  have ht := tangent_strict hL hF hE hI b (L.step s a) q hq hb hn
  have hmul := mul_neg_of_pos_of_neg (show 0 < 1 + φ by linarith) ht
  have hh := hbnd [a] ha.1
  have hh' := ha.2 _ hop.1
  rw [he, hpq] at hh'
  rw [run_singleton, hpq] at hh
  nlinarith
private lemma optimal_sell {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (s b : S) (φ p q : ℝ) (hφ : 0 < φ) (hf : φ < 1) (hq : 0 < q)
    (hpq : p = (1 - φ) * q) (hb : L.NoArb 0 q b) (hxb : L.stock hL hF hE b ≤ L.stock hL hF hE s) :
    L.Optimal φ p s (route hL hF hE s b) ∧
    ∀ a, L.Optimal φ p s a → L.step s a = b := by
  have hyb := (stock_le_iff_cash_le hL hF hE hI b s).mp hxb
  have he : L.profit φ p [route hL hF hE s b] =
      (L.stock hL hF hE b - L.stock hL hF hE s) * p +
      (1 - φ) * (L.cash hL hF hE b - L.cash hL hF hE s) := by
    rw [route_profit hL hF hE hI, abs_of_nonneg (sub_nonneg.mpr hyb)]
    ring
  have hbnd (w : List A) (hw : L.legal s w) :=
    profit_bound_minus hL hF hE hI s w φ p hφ.le hw
  have hop : L.Optimal φ p s (route hL hF hE s b) := by
    refine ⟨route_legal hL hF hE s b, fun w hw => ?_⟩
    have ht := tangent hL hF hE hI b (L.run s w) q hb
    have hmul := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - φ by linarith) ht
    rw [he, hpq]
    have hh := hbnd w hw
    rw [hpq] at hh
    nlinarith
  refine ⟨hop, fun a ha => ?_⟩
  by_contra hn
  have ht := tangent_strict hL hF hE hI b (L.step s a) q hq hb hn
  have hmul := mul_neg_of_pos_of_neg (show 0 < 1 - φ by linarith) ht
  have hh := hbnd [a] ha.1
  have hh' := ha.2 _ hop.1
  rw [he, hpq] at hh'
  rw [run_singleton, hpq] at hh
  nlinarith
private lemma band_strict {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (s t : S) (φ p q : ℝ) (hφ : 0 < φ) (hp : 0 < p) (hq : 0 < q)
    (hs : L.NoArb 0 q s) (hl : (1 - φ) * q ≤ p) (hu : p ≤ (1 + φ) * q)
    (ht : t ≠ s) : (L.stock hL hF hE t - L.stock hL hF hE s) * p +
      (L.cash hL hF hE t - L.cash hL hF hE s) -
        φ * |L.cash hL hF hE t - L.cash hL hF hE s| < 0 := by
  have htan := tangent_strict hL hF hE hI s t q hq hs ht
  by_cases hx : L.stock hL hF hE s ≤ L.stock hL hF hE t
  · have hy := (stock_le_iff_cash_le hL hF hE hI s t).mp hx
    rw [abs_of_nonpos (sub_nonpos.mpr hy)]
    have hmul := mul_neg_of_pos_of_neg (show 0 < 1 + φ by linarith) htan
    have hb := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hx)
    nlinarith
  · have hxt : L.stock hL hF hE t < L.stock hL hF hE s := lt_of_not_ge hx
    have hy := (stock_le_iff_cash_le hL hF hE hI t s).mp hxt.le
    rw [abs_of_nonneg (sub_nonneg.mpr hy)]
    by_cases hf : φ < 1
    · have hmul := mul_neg_of_pos_of_neg (show 0 < 1 - φ by linarith) htan
      have hb := mul_le_mul_of_nonpos_left hl (sub_nonpos.mpr hxt.le)
      nlinarith
    · have hmul := mul_neg_of_neg_of_pos (sub_neg.mpr hxt) hp
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show 1 - φ ≤ 0 by linarith)
        (sub_nonneg.mpr hy)]
private lemma optimal_stay {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (s : S) (φ p q : ℝ) (hφ : 0 < φ) (hp : 0 < p) (hq : 0 < q)
    (hs : L.NoArb 0 q s) (hl : (1 - φ) * q ≤ p) (hu : p ≤ (1 + φ) * q) :
    L.Optimal φ p s L.null ∧ ∀ a, L.Optimal φ p s a → L.step s a = s := by
  have hz : L.profit φ p [L.null] = 0 := by simp [profit, hL.2.2.2.1, hL.2.2.2.2.1]
  have hop : L.Optimal φ p s L.null :=
    ⟨hL.2.1 s, fun w hw => hz ▸ band_noArb s φ p q hφ.le hp hq hs hl hu w hw⟩
  refine ⟨hop, fun a ha => ?_⟩
  by_contra hn
  have ht := band_strict hL hF hE hI s (L.step s a) φ p q hφ hp hq hs hl hu hn
  have hh := potentials hL hF hE hI s [a] ha.1
  have hb := ha.2 [L.null] hop.1
  rw [hz] at hb
  simp only [run_singleton, x_singleton, y_singleton] at hh
  simp only [profit, x_singleton, y_singleton, volume_singleton, hh.1, hh.2] at hb
  linarith
private lemma exists_optimal {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (s : S) (φ p : ℝ) (hφ : 0 < φ) (hp : 0 < p) :
    ∃ a, L.Optimal φ p s a := by
  obtain ⟨q, hq, hs⟩ := hE s
  by_cases hu : p ≤ (1 + φ) * q
  · by_cases hl : (1 - φ) * q ≤ p
    · exact ⟨L.null, (optimal_stay hL hF hE hI s φ p q hφ hp hq hs hl hu).1⟩
    · have hf : φ < 1 := by nlinarith
      have hden : 0 < 1 - φ := sub_pos.mpr hf
      let r : {r : ℝ // 0 < r} := ⟨p / (1 - φ), div_pos hp hden⟩
      have hrq : (r : ℝ) ≤ q := (div_le_iff₀ hden).mpr (by nlinarith)
      have hx := stock_mono_price hL hF hE hI (eqState hF r) s r q r.property hq
        (eqState_noArb hF r) hs hrq
      exact ⟨_, (optimal_sell hL hF hE hI s (eqState hF r) φ p r hφ hf r.property
        (by dsimp [r]; field_simp) (eqState_noArb hF r) hx).1⟩
  · have hden : 0 < 1 + φ := by linarith
    let r : {r : ℝ // 0 < r} := ⟨p / (1 + φ), div_pos hp hden⟩
    have hqr : q ≤ (r : ℝ) := (le_div_iff₀ hden).mpr (by nlinarith)
    have hx := stock_mono_price hL hF hE hI s (eqState hF r) q r hq r.property
      hs (eqState_noArb hF r) hqr
    exact ⟨_, (optimal_buy hL hF hE hI s (eqState hF r) φ p r hφ r.property
      (by dsimp [r]; field_simp) (eqState_noArb hF r) hx).1⟩
/-- For a lawful, frictionless, efficient and path-independent pool, at a positive
price and fee, the greedy action is legal and maximizes profit over all legal
sequences from its starting state. -/
theorem greedy_optimal {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (s : S) (φ p : ℝ) (hφ : 0 < φ) (hp : 0 < p) :
    L.Optimal φ p s (L.greedy φ p s) := by
  have he := exists_optimal hL hF hE hI s φ p hφ hp
  simp only [greedy, dite_eq_left he]
  exact Classical.choose_spec he
private lemma greedy_cases {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (s : S) (φ p : ℝ) (hφ : 0 < φ) (hp : 0 < p) :
    (∃ q, 0 < q ∧ L.NoArb 0 q (L.step s (L.greedy φ p s)) ∧
      p = (1 + φ) * q ∧ L.stock hL hF hE s ≤ L.stock hL hF hE (L.step s (L.greedy φ p s))) ∨
    (∃ q, 0 < q ∧ L.NoArb 0 q (L.step s (L.greedy φ p s)) ∧
      φ < 1 ∧ p = (1 - φ) * q ∧ L.stock hL hF hE (L.step s (L.greedy φ p s)) ≤ L.stock hL hF hE s) ∨
    L.step s (L.greedy φ p s) = s := by
  have hg := greedy_optimal hL hF hE hI s φ p hφ hp
  obtain ⟨q, hq, hs⟩ := hE s
  by_cases hu : p ≤ (1 + φ) * q
  · by_cases hl : (1 - φ) * q ≤ p
    · exact .inr (.inr ((optimal_stay hL hF hE hI s φ p q hφ hp hq hs hl hu).2 _ hg))
    · have hf : φ < 1 := by nlinarith
      have hden : 0 < 1 - φ := sub_pos.mpr hf
      let r : {r : ℝ // 0 < r} := ⟨p / (1 - φ), div_pos hp hden⟩
      have hrq : (r : ℝ) ≤ q := (div_le_iff₀ hden).mpr (by nlinarith)
      have hx := stock_mono_price hL hF hE hI (eqState hF r) s r q r.property hq
        (eqState_noArb hF r) hs hrq
      have he : p = (1 - φ) * (r : ℝ) := by dsimp [r]; field_simp
      have hd := (optimal_sell hL hF hE hI s (eqState hF r) φ p r hφ hf r.property
        he (eqState_noArb hF r) hx).2 _ hg
      exact .inr (.inl ⟨r, r.property, hd.symm ▸ eqState_noArb hF r, hf, he, hd.symm ▸ hx⟩)
  · have hden : 0 < 1 + φ := by linarith
    let r : {r : ℝ // 0 < r} := ⟨p / (1 + φ), div_pos hp hden⟩
    have hqr : q ≤ (r : ℝ) := (le_div_iff₀ hden).mpr (by nlinarith)
    have hx := stock_mono_price hL hF hE hI s (eqState hF r) q r hq r.property
      hs (eqState_noArb hF r) hqr
    have he : p = (1 + φ) * (r : ℝ) := by dsimp [r]; field_simp
    have hd := (optimal_buy hL hF hE hI s (eqState hF r) φ p r hφ r.property
      he (eqState_noArb hF r) hx).2 _ hg
    exact .inl ⟨r, r.property, hd.symm ▸ eqState_noArb hF r, he, hd.symm ▸ hx⟩
private lemma noArb_above_buy {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (b t : S) (φ p q : ℝ) (hφ : 0 < φ) (hq : 0 < q)
    (hpq : p = (1 + φ) * q) (hb : L.NoArb 0 q b) (ht : L.NoArb φ p t) :
    L.stock hL hF hE b ≤ L.stock hL hF hE t := by
  by_contra hn
  have hx : L.stock hL hF hE t < L.stock hL hF hE b := lt_of_not_ge hn
  have hne : t ≠ b := fun he => (ne_of_lt hx) (congrArg (L.stock hL hF hE) he)
  have hy := (stock_le_iff_cash_le hL hF hE hI t b).mp hx.le
  have ha := ht [route hL hF hE t b] (route_legal hL hF hE t b)
  rw [route_profit hL hF hE hI, abs_of_nonpos (sub_nonpos.mpr hy), hpq] at ha
  have hh := tangent_strict hL hF hE hI b t q hq hb hne
  have hm := mul_neg_of_pos_of_neg (show 0 < 1 + φ by linarith) hh
  nlinarith
private lemma noArb_below_sell {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (b t : S) (φ p q : ℝ) (_hφ : 0 < φ) (hf : φ < 1) (hq : 0 < q)
    (hpq : p = (1 - φ) * q) (hb : L.NoArb 0 q b) (ht : L.NoArb φ p t) :
    L.stock hL hF hE t ≤ L.stock hL hF hE b := by
  by_contra hn
  have hx : L.stock hL hF hE b < L.stock hL hF hE t := lt_of_not_ge hn
  have hne : t ≠ b := fun he => (ne_of_lt hx) (congrArg (L.stock hL hF hE) he).symm
  have hy := (stock_le_iff_cash_le hL hF hE hI b t).mp hx.le
  have ha := ht [route hL hF hE t b] (route_legal hL hF hE t b)
  rw [route_profit hL hF hE hI, abs_of_nonneg (sub_nonneg.mpr hy), hpq] at ha
  have hh := tangent_strict hL hF hE hI b t q hq hb hne
  have hm := mul_neg_of_pos_of_neg (show 0 < 1 - φ by linarith) hh
  nlinarith
private lemma greedy_between {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (s t : S) (φ p : ℝ) (hφ : 0 < φ) (hp : 0 < p)
    (ht : L.NoArb φ p t) :
    |L.cash hL hF hE (L.step s (L.greedy φ p s)) - L.cash hL hF hE s| +
      |L.cash hL hF hE t - L.cash hL hF hE (L.step s (L.greedy φ p s))| =
      |L.cash hL hF hE t - L.cash hL hF hE s| := by
  rcases greedy_cases hL hF hE hI s φ p hφ hp with h | h | h
  · obtain ⟨q, hq, hb, he, hx⟩ := h
    have ha := noArb_above_buy hL hF hE hI _ t φ p q hφ hq he hb ht
    have h1 := (stock_le_iff_cash_le hL hF hE hI _ _).mp hx
    have h2 := (stock_le_iff_cash_le hL hF hE hI _ _).mp ha
    rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2),
      abs_of_nonpos (sub_nonpos.mpr (h2.trans h1))]
    ring
  · obtain ⟨q, hq, hb, hf, he, hx⟩ := h
    have ha := noArb_below_sell hL hF hE hI _ t φ p q hφ hf hq he hb ht
    have h1 := (stock_le_iff_cash_le hL hF hE hI _ _).mp hx
    have h2 := (stock_le_iff_cash_le hL hF hE hI _ _).mp ha
    rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr h2),
      abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
    ring
  · rw [h]
    simp
/-- For a lawful, frictionless, efficient and path-independent pool, at a positive
price and fee, a greedy trade leaves the pool in a no-arbitrage state. -/
theorem greedy_noArb {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (s : S) (φ p : ℝ) (hφ : 0 < φ) (hp : 0 < p) :
    L.NoArb φ p (L.step s (L.greedy φ p s)) := by
  have h := greedy_optimal hL hF hE hI s φ p hφ hp
  exact optimal_noArb hL s φ p _ h.1 h.2
private lemma greedy_volume {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (s : S) (φ p : ℝ) (hφ : 0 < φ) (hp : 0 < p) :
    L.volume [L.greedy φ p s] =
      |L.cash hL hF hE (L.step s (L.greedy φ p s)) - L.cash hL hF hE s| := by
  have h := potentials hL hF hE hI s [L.greedy φ p s]
    (greedy_optimal hL hF hE hI s φ p hφ hp).1
  simpa only [volume_singleton, y_singleton, run_singleton] using congrArg abs h.2
/-- For a lawful, frictionless, efficient and path-independent pool, the greedy trade
at a positive price and fee earns at least the zero profit of the empty sequence. -/
theorem greedy_nonneg {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (s : S) (φ p : ℝ) (hφ : 0 < φ) (hp : 0 < p) :
    0 ≤ L.profit φ p [L.greedy φ p s] := by
  simpa only [profit_nil] using (greedy_optimal hL hF hE hI s φ p hφ hp).2 [] (hL.1 s)
/-- Executing the singleton greedy trades reproduces the greedy state sequence. -/
theorem states_simple {S A : Type*} {L : LiquidityPool S A} (φ : ℝ) (P : ℕ → ℝ) :
    L.states (L.simpleTrade φ P) = L.simpleState φ P := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [states, simpleTrade, run_singleton, ih, simpleState]
/-- For a lawful, frictionless, efficient and path-independent pool, with a positive
fee `φ` and positive block prices, any legal block-trade sequence ending each block in a
no-arbitrage state uses at least the greedy volume plus the absolute cash-potential gap
at the terminal state. -/
theorem volume_comparison {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (φ : ℝ) (P : ℕ → ℝ) (hφ : 0 < φ) (hp : ∀ n, 0 < P n)
    (W : ℕ → List A) (hw : ∀ i, L.legal (L.states W i) (W i))
    (hna : ∀ i, L.NoArb φ (P (i + 1)) (L.states W (i + 1))) (n : ℕ) :
    L.totalVolume (L.simpleTrade φ P) n +
      |L.cash hL hF hE (L.states W n) - L.cash hL hF hE (L.simpleState φ P n)| ≤
      L.totalVolume W n := by
  induction n with
  | zero => simp [totalVolume, states, simpleState]
  | succ n ih =>
    have hg := greedy_between hL hF hE hI (L.simpleState φ P n) (L.states W (n + 1))
      φ (P (n + 1)) hφ (hp _) (hna n)
    have hv := greedy_volume hL hF hE hI (L.simpleState φ P n) φ (P (n + 1)) hφ (hp _)
    have hy := (potentials hL hF hE hI _ _ (hw n)).2
    have hh := abs_sub_le (L.cash hL hF hE (L.states W (n + 1))) (L.cash hL hF hE (L.states W n))
      (L.cash hL hF hE (L.simpleState φ P n))
    have ha := abs_y_le_volume (L := L) (W n)
    rw [hy] at ha
    change |L.cash hL hF hE (L.states W (n + 1)) - L.cash hL hF hE (L.states W n)| ≤
      L.volume (W n) at ha
    simp only [totalVolume, Finset.sum_range_succ] at ih ⊢
    change L.volume [L.greedy φ (P (n + 1)) (L.simpleState φ P n)] = _ at hv
    change _ + |L.cash hL hF hE (L.states W (n + 1)) -
      L.cash hL hF hE (L.simpleState φ P (n + 1))| = _ at hg
    change _ + L.volume [L.greedy φ (P (n + 1)) (L.simpleState φ P n)] + _ ≤ _
    rw [hv]
    change _ + |L.cash hL hF hE (L.simpleState φ P (n + 1)) -
      L.cash hL hF hE (L.simpleState φ P n)| + _ ≤ _
    change |L.cash hL hF hE (L.simpleState φ P (n + 1)) -
      L.cash hL hF hE (L.simpleState φ P n)| + _ = _ at hg
    linarith
/-- For a lawful, frictionless, efficient and path-independent pool, the PnL of legal
block trades is the terminal marked value less the fees and the accumulated pre-trade
stock exposure to price changes. -/
theorem pnl_account {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (φ : ℝ) (P : ℕ → ℝ) (W : ℕ → List A)
    (hw : ∀ i, L.legal (L.states W i) (W i)) (n : ℕ) :
    L.pnl φ P W n = L.stock hL hF hE (L.states W n) * P n + L.cash hL hF hE (L.states W n) -
      φ * L.totalVolume W n -
      ∑ i ∈ Finset.range n, L.stock hL hF hE (L.states W i) * (P (i + 1) - P i) := by
  induction n with
  | zero => simp [pnl, totalVolume, states, (initial_potentials hL hF hE hI).1,
      (initial_potentials hL hF hE hI).2]
  | succ n ih =>
    have h := potentials hL hF hE hI _ _ (hw n)
    change L.x (W n) = L.stock hL hF hE (L.states W (n + 1)) - L.stock hL hF hE (L.states W n) ∧
      L.y (W n) = L.cash hL hF hE (L.states W (n + 1)) - L.cash hL hF hE (L.states W n) at h
    rw [pnl, Finset.sum_range_succ]
    change L.pnl φ P W n + L.profit φ (P (n + 1)) (W n) = _
    rw [ih]
    simp only [totalVolume, Finset.sum_range_succ, profit, h.1, h.2]
    ring
private lemma simple_legal {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (φ : ℝ) (P : ℕ → ℝ) (hφ : 0 < φ) (hp : ∀ i, 0 < P i) (i : ℕ) :
    L.legal (L.states (L.simpleTrade φ P) i) (L.simpleTrade φ P i) := by
  rw [states_simple]
  exact (greedy_optimal hL hF hE hI _ φ _ hφ (hp _)).1
/-- For a lawful, frictionless, efficient and path-independent pool, with a positive
fee `φ` and positive block prices, the PnL of legal trades ending each block in a
no-arbitrage state is bounded above by greedy PnL plus the sum of pre-trade
stock-potential gaps (greedy minus competitor) times the corresponding price increments. -/
theorem pnl_comparison {S A : Type*} {L : LiquidityPool S A}
    (hL : L.Laws) (hF : L.Frictionless) (hE : L.Efficient) (hI : L.PathIndependent)
    (φ : ℝ) (P : ℕ → ℝ) (hφ : 0 < φ) (hp : ∀ i, 0 < P i)
    (W : ℕ → List A) (hw : ∀ i, L.legal (L.states W i) (W i))
    (hna : ∀ i, L.NoArb φ (P (i + 1)) (L.states W (i + 1))) (n : ℕ) :
    L.pnl φ P W n ≤ L.pnl φ P (L.simpleTrade φ P) n +
      ∑ i ∈ Finset.range n,
        (L.stock hL hF hE (L.simpleState φ P i) - L.stock hL hF hE (L.states W i)) *
          (P (i + 1) - P i) := by
  cases n with
  | zero => simp [pnl]
  | succ n =>
    have hv := volume_comparison hL hF hE hI φ P hφ hp W hw hna (n + 1)
    have hg := greedy_noArb hL hF hE hI (L.simpleState φ P n) φ (P (n + 1)) hφ (hp _)
    change L.NoArb φ (P (n + 1)) (L.simpleState φ P (n + 1)) at hg
    have hb := hg [route hL hF hE (L.simpleState φ P (n + 1)) (L.states W (n + 1))]
      (route_legal hL hF hE _ _)
    rw [route_profit hL hF hE hI] at hb
    rw [pnl_account hL hF hE hI φ P W hw,
      pnl_account hL hF hE hI φ P _ (simple_legal hL hF hE hI φ P hφ hp),
      states_simple]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    nlinarith
end LiquidityPool
