/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.StochasticOrder.StrassenFiniteCoupling
public import MathlibExt.Probability.FiniteStatisticalDistance
import MathlibExt.Probability.FiniteTransport
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Peres–Winkler censoring for finite monotone heat baths

A deterministic list specifies the order of site updates. A sublist skips updates without
reordering the ones it keeps. For positive equilibrium weights on the allowed configurations
of an attractive finite spin system started from its top
state, skipping updates gives a stochastically larger law and cannot decrease distance
to equilibrium in total variation. The comparison holds more generally when the initial
density relative to equilibrium is increasing.

A key labels each heat-bath fiber. The spin specialization uses the actual off-site
configuration as its key, so the fiber can include hard constraints. On a totally ordered
fiber, reversibility bounds the flow into any upper set by the reverse flow when the
initial density is increasing. Attractiveness is used to preserve the density order and
to compare common updates later in the schedule. The proof uses finite stochastic
domination and Strassen's theorem to compare averages of increasing functions.

Source: D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains
and Mixing Times*, 2nd ed., §22.6, Thm. 22.20 and Lemmas 22.21–22.24, pp. 314–316.
Their notes attribute the censoring inequality to Peres and Winkler (2013).
-/

noncomputable section
open Finset Matrix StatMech.Probability
open MathlibExt.Probability.MarkovMixing (tvDist)
open scoped NNReal
namespace MathlibExt.Probability.HeatBathCensoring
variable {S B I : Type*} [Fintype S] [DecidableEq B]

private abbrev fiber (b : S → B) (x : S) := univ.filter (fun y ↦ b y = b x)

/-- **Conditional heat bath.** The key $b(x)$ records the configuration outside the updated
site. A step chooses $y$ in the same fiber with probability proportional to its equilibrium
weight $\rho(y)$ when the fiber has positive equilibrium mass. If that mass is zero, the
formula gives a zero row, not a probability distribution.

Source: Levin and Peres, *Markov Chains and Mixing Times*, 2nd ed.,
[§22.6, (22.9), p. 315](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=331). -/
@[expose] public def kernel (ρ : S → ℝ≥0) (b : S → B) : Matrix S S ℝ≥0 :=
  .of fun x y ↦ if b y = b x then ρ y / ∑ z ∈ univ.filter (fun v ↦ b v = b x), ρ z else 0

private lemma positive (ρ : S → ℝ≥0) (pos : ∀ x, 0 < ρ x) (b : S → B) (x : S) :
    0 < ∑ y ∈ fiber b x, ρ y :=
  (pos x).trans_le (single_le_sum (fun _ _ ↦ zero_le) (by simp [fiber]))

/-- **Normalization and detailed balance.** Positive weights yield unit heat-bath row sums
and $\rho(x)K(x,y)=\rho(y)K(y,x)$. No ordering or attractiveness is needed for either fact.

Source: the conditional update of Levin and Peres,
[§22.6, (22.9), p. 315](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=331). -/
public theorem rows_balance (ρ : S → ℝ≥0) (pos : ∀ x, 0 < ρ x) (b : S → B) :
    (∀ x, ∑ y, kernel ρ b x y = 1) ∧
      ∀ x y, ρ x * kernel ρ b x y = ρ y * kernel ρ b y x := by
  constructor
  · intro x; simp only [kernel, of_apply, ← sum_filter, ← sum_div]
    exact div_self (positive ρ pos b x).ne'
  · intro x y; by_cases e : b x = b y
    · simp [kernel, e, div_eq_mul_inv, mul_left_comm]
    · simp [kernel, e, Ne.symm e]

private lemma total (p : S → ℝ≥0) {K : Matrix S S ℝ≥0} (rows : ∀ x, ∑ y, K x y = 1) :
    ∑ y, (p ᵥ* K) y = ∑ x, p x := by
  simp only [vecMul, dotProduct]; rw [sum_comm]; simp only [← mul_sum, rows, mul_one]

/-- **Fiber mass and conditional resampling.** For strictly positive equilibrium weights
$\rho$, an update preserves the old mass of each fiber $F_y$, redistributing it in the
equilibrium proportions: $(pK)(y)=p(F_y)\rho(y)/\rho(F_y)$. The starting mass $p(F_y)$
may be zero; the denominator $\rho(F_y)$ is positive.

Source: Levin and Peres,
[§22.6, (22.9), p. 315](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=331). -/
public theorem fiber_update (ρ : S → ℝ≥0) (pos : ∀ x, 0 < ρ x) (p : S → ℝ≥0) (b : S → B) (y : S) :
    let F := univ.filter (fun x ↦ b x = b y)
    (p ᵥ* kernel ρ b) y = (∑ x ∈ F, p x) * ρ y / (∑ x ∈ F, ρ x) ∧
      (∑ x ∈ F, (p ᵥ* kernel ρ b) x) = ∑ x ∈ F, p x := by
  have value (z : S) : (p ᵥ* kernel ρ b) z =
      (∑ x ∈ fiber b z, p x) * ρ z / (∑ x ∈ fiber b z, ρ x) := by
    rw [sum_mul, sum_div, sum_filter]; apply sum_congr rfl; intro x _
    by_cases eq : b x = b z
    · simp [kernel, fiber, eq, mul_div_assoc]
    · simp [kernel, eq, Ne.symm eq]
  refine ⟨value y, ?_⟩
  have e (x : S) (hx : x ∈ fiber b y) : fiber b x = fiber b y := by
    simp [fiber, (mem_filter.mp hx).2]
  change (∑ x ∈ fiber b y, (p ᵥ* kernel ρ b) x) = _
  rw [sum_congr rfl (fun x hx ↦ (value x).trans (by rw [e x hx]))]
  rw [← sum_div, ← mul_sum, mul_div_cancel_right₀ _ (positive ρ pos b y).ne']

/-- **Transport of the density.** After a conditional update, the density relative to positive
$\rho$ at $y$ is the conditional average of the old density in the fiber of $y$.

Source: Levin and Peres,
[§22.6, Lemma 22.21, p. 315](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=331). -/
public theorem density_step (ρ : S → ℝ≥0) (pos : ∀ x, 0 < ρ x) (p : S → ℝ≥0) (b : S → B) (y : S) :
    (p ᵥ* kernel ρ b) y / ρ y = ∑ x, kernel ρ b y x * (p x / ρ x) := by
  rw [div_eq_iff (pos y).ne', sum_mul]; apply sum_congr rfl; intro x _
  have eq := (rows_balance ρ pos b).2 x y
  calc p x * kernel ρ b x y = (p x / ρ x) * (ρ x * kernel ρ b x y) := by
         rw [← mul_assoc, div_mul_cancel₀ _ (pos _).ne']
       _ = _ := by rw [eq]; ring

variable [PartialOrder S]

private lemma dom_expect {p q : S → ℝ≥0} (mass : ∑ x, p x = ∑ x, q x) (dom : StochasticDom p q)
    {g : S → ℝ≥0} (hg : Monotone g) : ∑ x, p x * g x ≤ ∑ x, q x * g x := by
  classical
  obtain ⟨C, hC⟩ := (strassen_finite mass).mp dom
  calc _ = ∑ x, ∑ y, C (x, y) * g x := by simp only [← sum_mul, hC.fst_marginal]
       _ ≤ ∑ x, ∑ y, C (x, y) * g y := by
         apply sum_le_sum; intro x _; apply sum_le_sum; intro y _; by_cases h : x ≤ y
         · exact mul_le_mul_of_nonneg_left (hg h) zero_le
         · simp [hC.supported x y h]
       _ = _ := by rw [sum_comm]; simp only [← sum_mul, hC.snd_marginal]

private lemma dom_step {p q : S → ℝ≥0} (mass : ∑ x, p x = ∑ x, q x) (dom : StochasticDom p q)
    {K : Matrix S S ℝ≥0} (mono : ∀ ⦃x y⦄, x ≤ y → StochasticDom (K x) (K y)) :
    StochasticDom (p ᵥ* K) (q ᵥ* K) := by
  intro U up
  have h (r : S → ℝ≥0) : ∑ y ∈ U, (r ᵥ* K) y = ∑ x, r x * (∑ y ∈ U, K x y) := by
    simp only [vecMul, dotProduct]; rw [sum_comm]; simp only [mul_sum]
  rw [h, h]; exact dom_expect mass dom (fun _ _ xy ↦ mono xy U up)

/-- **A single update moves an increasing density down in stochastic order.** For strictly
positive $\rho$ and comparable states within each fiber, the updated law is dominated by $p$
whenever $p/\rho$ is increasing. An upper set can gain mass from below only across pairs whose
reverse flow is at least as large. No monotonicity of the heat-bath kernel is needed here.

Source: Levin and Peres,
[Lemmas 22.23–22.24, pp. 315–316](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=331). -/
public theorem update_le (ρ : S → ℝ≥0) (pos : ∀ x, 0 < ρ x) (p : S → ℝ≥0)
    (inc : Monotone (fun x ↦ p x / ρ x)) (b : S → B)
    (chain : ∀ x y, b x = b y → x ≤ y ∨ y ≤ x) : StochasticDom (p ᵥ* kernel ρ b) p := by
  classical
  let K := kernel ρ b; obtain ⟨rows, bal⟩ := rows_balance ρ pos b
  intro U up
  have flux (x y : S) (xx : x ∉ U) (yy : y ∈ U) : p x * K x y ≤ p y * K y x := by
    by_cases e : b x = b y
    · have le := (chain x y e).resolve_right (fun yx ↦ xx (up yx yy))
      calc _ = (p x / ρ x) * (ρ x * K x y) := by rw [← mul_assoc, div_mul_cancel₀ _ (pos _).ne']
           _ = (p x / ρ x) * (ρ y * K y x) := by rw [bal]
           _ ≤ (p y / ρ y) * (ρ y * K y x) := mul_le_mul_of_nonneg_right (inc le) zero_le
           _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ (pos _).ne']
    · simp [K, kernel, e, Ne.symm e]
  have bal' : ∑ x ∈ Uᶜ, ∑ y ∈ U, p x * K x y ≤ ∑ x ∈ U, ∑ y ∈ Uᶜ, p x * K x y := by
    rw [sum_comm (s := U) (t := Uᶜ)]
    exact sum_le_sum fun x hx ↦ sum_le_sum fun y hy ↦ flux x y (mem_compl.mp hx) hy
  have eq : ∑ y ∈ U, (p ᵥ* K) y =
      (∑ x ∈ U, ∑ y ∈ U, p x * K x y) + ∑ x ∈ Uᶜ, ∑ y ∈ U, p x * K x y := by
    simp only [vecMul, dotProduct]; rw [sum_comm, sum_add_sum_compl]
  have eq' : ∑ x ∈ U, p x = (∑ x ∈ U, ∑ y ∈ U, p x * K x y) + ∑ x ∈ U, ∑ y ∈ Uᶜ, p x * K x y := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro x _
    rw [sum_add_sum_compl, ← mul_sum, rows, mul_one]
  change (∑ y ∈ U, (p ᵥ* K) y) ≤ _; rw [eq, eq']; exact add_le_add_right bal' _

/-- **TV comparison from an increasing density.** For three probability weights with
$\rho>0$, if $p/\rho$ is increasing and $p$ is stochastically dominated by $q$, then
$p$ is no farther than $q$ from $\rho$ in total variation. No density condition on $q$
is needed. The witnessing upper set is $\{p>\rho\}$.

Source: Levin and Peres,
[§22.6, Lemma 22.22, p. 315](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=331). -/
public theorem tv_of_dom {ρ p q : S → ℝ≥0} (pos : ∀ x, 0 < ρ x)
    (r1 : ∑ x, ρ x = 1) (p1 : ∑ x, p x = 1) (q1 : ∑ x, q x = 1)
    (inc : Monotone (fun x ↦ p x / ρ x)) (dom : StochasticDom p q) :
    tvDist (fun x ↦ (p x : ℝ)) (fun x ↦ (ρ x : ℝ)) ≤
      tvDist (fun x ↦ (q x : ℝ)) (fun x ↦ (ρ x : ℝ)) := by
  classical
  let U := univ.filter (fun x ↦ ρ x < p x)
  have up : ∀ ⦃x y⦄, x ≤ y → x ∈ U → y ∈ U := by
    intro x y le hx; apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
    exact (one_lt_div (pos y)).mp
      (((one_lt_div (pos x)).mpr (mem_filter.mp hx).2).trans_le (inc le))
  have h1 : ∑ x, (p x : ℝ) = 1 := by exact_mod_cast p1
  have h2 : ∑ x, (ρ x : ℝ) = 1 := by exact_mod_cast r1
  have h3 : ∑ x, (q x : ℝ) = 1 := by exact_mod_cast q1
  have d := MathlibExt.Probability.FiniteStatisticalDistance.sum_min_eq_one_sub_tvDist h1 h2
  have sumpos : (∑ x ∈ U, ((p x : ℝ) - ρ x)) = ∑ x, ((p x : ℝ) - min (p x : ℝ) (ρ x)) := by
    rw [sum_filter]; apply sum_congr rfl; intro x _; by_cases h : ρ x < p x
    · simp [h, min_eq_right (show (ρ x : ℝ) ≤ p x from h.le)]
    · simp [h, min_eq_left (show (p x : ℝ) ≤ ρ x from le_of_not_gt h)]
  rw [sum_sub_distrib, sum_sub_distrib, h1, d] at sumpos
  have upper : ∑ x ∈ U, (p x : ℝ) ≤ ∑ x ∈ U, (q x : ℝ) := by exact_mod_cast dom U up
  have event := MathlibExt.Probability.FiniteTransport.abs_event_sub_le_tvDist _ _
    (h3.trans h2.symm) U
  have bound := (le_abs_self _).trans event; linarith

/-- **A deterministic scan.** Process the schedule from left to right. An entry $i$
resamples the fiber selected by its key $b_i$ under $\rho$. The empty scan leaves the
starting law unchanged, and a site can occur repeatedly.

Source: Levin and Peres,
[§22.6, Thm. 22.20, p. 314](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=330). -/
@[expose] public def scan (ρ : S → ℝ≥0) (b : I → S → B) (l : List I) (p : S → ℝ≥0) : S → ℝ≥0 :=
  l.foldl (fun r i ↦ r ᵥ* kernel ρ (b i)) p

/-- **Attractive heat baths.** For ordered starting states the two equilibrium
conditional rows at each site are stochastically ordered. This compares individual
kernels, not the laws after a whole or censored schedule.

Source: the monotone spin-system condition of Levin and Peres,
[§22.3, Prop. 22.7 and §22.3.1, pp. 308–309](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=324). -/
@[expose] public def Attractive (ρ : S → ℝ≥0) (b : I → S → B) : Prop :=
  ∀ i, ∀ ⦃x y : S⦄, x ≤ y → StochasticDom (kernel ρ (b i) x) (kernel ρ (b i) y)

private lemma inc_step {ρ p : S → ℝ≥0} (pos : ∀ x, 0 < ρ x) (inc : Monotone (fun x ↦ p x / ρ x))
    {b : I → S → B} (attr : Attractive ρ b) (i : I) :
    Monotone (fun x ↦ (p ᵥ* kernel ρ (b i)) x / ρ x) := by
  intro x y xy; dsimp only; rw [density_step ρ pos, density_step ρ pos]
  have rows := (rows_balance ρ pos (b i)).1
  exact dom_expect ((rows x).trans (rows y).symm) (attr i xy) inc

omit [PartialOrder S] in
private lemma scan_mass (ρ : S → ℝ≥0) (pos : ∀ x, 0 < ρ x) (b : I → S → B) (l : List I)
    (p : S → ℝ≥0) :
    ∑ x, scan ρ b l p x = ∑ x, p x := by
  induction l generalizing p with
  | nil => rfl
  | cons i is ih => exact (ih _).trans (total p (rows_balance ρ pos (b i)).1)

private lemma propagation {ρ : S → ℝ≥0} (pos : ∀ x, 0 < ρ x) {b : I → S → B}
    (attr : Attractive ρ b) (chains : ∀ i x y, b i x = b i y → x ≤ y ∨ y ≤ x)
    {short long : List I} (sub : short.Sublist long) {p q : S → ℝ≥0}
    (mass : ∑ x, p x = ∑ x, q x) (dom : StochasticDom p q) (inc : Monotone (fun x ↦ p x / ρ x)) :
    StochasticDom (scan ρ b long p) (scan ρ b short q) ∧
      Monotone (fun x ↦ scan ρ b long p x / ρ x) := by
  induction sub generalizing p q with
  | slnil => exact ⟨dom, inc⟩
  | cons i sub ih =>
    have rows := (rows_balance ρ pos (b i)).1
    have d := update_le ρ pos p inc (b i) (chains i)
    exact ih ((total p rows).trans mass) (fun U hU ↦ (d U hU).trans (dom U hU))
      (inc_step pos inc attr i)
  | cons_cons i sub ih =>
    have rows := (rows_balance ρ pos (b i)).1
    exact ih ((total p rows).trans (mass.trans (total q rows).symm))
      (dom_step mass dom (attr i)) (inc_step pos inc attr i)

/-- **Peres–Winkler censoring inequality.** Take a positive equilibrium probability law on a
finite poset, and attractive conditional updates whose fibers are chains. From any
probability law with increasing density relative to equilibrium, retaining only a
subsequence of the prescribed updates gives a stochastically larger law. It cannot
reduce the total-variation distance to equilibrium. Both scans use the same initial law.

Source: Levin and Peres,
[Thm. 22.20, pp. 314–316](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=330);
Peres and Winkler (2013). The increasing-density start follows by the same induction. -/
public theorem censor {ρ p : S → ℝ≥0} (pos : ∀ x, 0 < ρ x) (r1 : ∑ x, ρ x = 1) (p1 : ∑ x, p x = 1)
    (inc : Monotone (fun x ↦ p x / ρ x)) {b : I → S → B} (attr : Attractive ρ b)
    (chains : ∀ i x y, b i x = b i y → x ≤ y ∨ y ≤ x) {short long : List I}
    (sub : short.Sublist long) :
    let full := scan ρ b long p
    let censored := scan ρ b short p
    StochasticDom full censored ∧ tvDist (fun x ↦ (full x : ℝ)) (fun x ↦ (ρ x : ℝ)) ≤
      tvDist (fun x ↦ (censored x : ℝ)) (fun x ↦ (ρ x : ℝ)) := by
  obtain ⟨d, h⟩ := propagation pos attr chains sub (p := p) (q := p) rfl (fun _ _ ↦ le_rfl) inc
  exact ⟨d, tv_of_dom pos r1 ((scan_mass ρ pos b long p).trans p1)
    ((scan_mass ρ pos b short p).trans p1) h d⟩

omit [PartialOrder S] in
/-- **The equilibrium law is unchanged by a scan.** Every individual conditional
resampling fixes the positive weight $\rho$, hence so does any finite schedule, whether
or not its kernel is attractive. Normalization of $\rho$ is unnecessary.

Source: the conditional update formula of Levin and Peres,
[§22.6, (22.9), p. 315](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=331). -/
public theorem stationary (ρ : S → ℝ≥0) (pos : ∀ x, 0 < ρ x) (b : I → S → B) (l : List I) :
    scan ρ b l ρ = ρ := by
  have step (i : I) : ρ ᵥ* kernel ρ (b i) = ρ := by
    funext x; have h := density_step ρ pos ρ (b i) x
    simp only [div_self (pos _).ne', mul_one, (rows_balance ρ pos (b i)).1] at h
    exact (div_eq_one_iff_eq (pos x).ne').mp h
  induction l with
  | nil => rfl
  | cons i l ih => change scan ρ b l (ρ ᵥ* kernel ρ (b i)) = ρ; rw [step, ih]

section Spins
variable {Spin : Type*} [LinearOrder Spin] [Fintype I] [DecidableEq I]

/-- **Off-site information.** For an allowed configuration $x$, mask coordinate $i$
and leave every other coordinate visible. Equal keys therefore mean agreement exactly
where a single-site heat bath conditions. The allowed state space can be constrained.

Source: Levin and Peres,
[§22.6, (22.9), p. 315](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=331). -/
@[expose] public def offSite {X : Set (I → Spin)} (i : I) (x : X) (j : I) : Option Spin :=
  if j = i then none else some (x.val j)

omit [Fintype I] in
private lemma fiber_order {X : Set (I → Spin)} (i : I) (x y : X) (eq : offSite i x = offSite i y) :
    x ≤ y ∨ y ≤ x := by
  have same (j : I) (ne : j ≠ i) : x.val j = y.val j := by simpa [offSite, ne] using congrFun eq j
  rcases le_total (x.val i) (y.val i) with le | le
  · left; intro j; by_cases e : j = i; exacts [e ▸ le, (same j e).le]
  · right; intro j; by_cases e : j = i; exacts [e ▸ le, (same j e).symm.le]

/-- **Censoring for a single-site spin system started at the top.** On any finite
set of allowed configurations over totally ordered spins, let $z$ dominate every
allowed state. If the positive equilibrium law has attractive single-site conditional
rows, deleting any updates from a fixed schedule started at $z$ gives a stochastically
larger law, no closer to equilibrium in total variation. No minimum configuration,
irreducibility, or full Cartesian product of spins is required.

Source: Levin and Peres,
[§22.6, Thm. 22.20, pp. 314–316](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=330);
Peres and Winkler (2013). -/
public theorem from_top {X : Set (I → Spin)} [Fintype X] [DecidableEq X] (z : X)
    (top : ∀ x, x ≤ z) (ρ : X → ℝ≥0) (pos : ∀ x, 0 < ρ x) (r1 : ∑ x, ρ x = 1)
    (attr : Attractive ρ offSite) {short long : List I} (sub : short.Sublist long) :
    let start (x : X) : ℝ≥0 := if x = z then 1 else 0
    let p := scan ρ offSite long start
    let q := scan ρ offSite short start
    StochasticDom p q ∧ tvDist (fun x ↦ (p x : ℝ)) (fun x ↦ (ρ x : ℝ)) ≤
      tvDist (fun x ↦ (q x : ℝ)) (fun x ↦ (ρ x : ℝ)) := by
  intro start p q; apply censor pos r1 (by simp [start]) _ attr fiber_order sub
  intro x y xy; by_cases e : x = z
  · subst x; have yz := le_antisymm (top y) xy; subst y; rfl
  · simp [start, e]

end Spins

/-- **Mixtures of censored schedules.** Choose among finitely many full schedules with
fixed probability weights, and choose a subsequence in each case. For an initial law with increasing
density relative to a strictly positive equilibrium law in an attractive system with chain fibers,
the unconditional full-scan law is still dominated by and no farther from equilibrium than the
unconditional censored law.
The schedule weights are common to the two experiments, not functions of the spin path.

Source: derived here from the deterministic censoring inequality of Peres and Winkler
(2013), as presented by Levin and Peres,
[§22.6, Thm. 22.20](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=330). -/
public theorem censor_mixture {J : Type*} [Fintype J] (w : J → ℝ≥0) (w1 : ∑ j, w j = 1)
    {ρ p : S → ℝ≥0} (pos : ∀ x, 0 < ρ x) (r1 : ∑ x, ρ x = 1) (p1 : ∑ x, p x = 1)
    (inc : Monotone (fun x ↦ p x / ρ x)) {b : I → S → B} (attr : Attractive ρ b)
    (chains : ∀ i x y, b i x = b i y → x ≤ y ∨ y ≤ x) (short long : J → List I)
    (sub : ∀ j, (short j).Sublist (long j)) :
    let mix (s : J → List I) (x : S) := ∑ j, w j * scan ρ b (s j) p x
    StochasticDom (mix long) (mix short) ∧
      tvDist (fun x ↦ (mix long x : ℝ)) (fun x ↦ (ρ x : ℝ)) ≤
      tvDist (fun x ↦ (mix short x : ℝ)) (fun x ↦ (ρ x : ℝ)) := by
  intro mix
  have h j := propagation pos attr chains (sub j) (p := p) (q := p) rfl (fun _ _ ↦ le_rfl) inc
  have mass (s : J → List I) : ∑ x, mix s x = 1 := by
    dsimp [mix]; rw [sum_comm]; simp only [← mul_sum, scan_mass ρ pos, p1, mul_one, w1]
  have d : StochasticDom (mix long) (mix short) := by
    intro U up; dsimp [mix]; rw [sum_comm, sum_comm (s := U)]; apply sum_le_sum; intro j _
    rw [← mul_sum, ← mul_sum]; exact mul_le_mul_of_nonneg_left ((h j).1 U up) zero_le
  refine ⟨d, tv_of_dom pos r1 (mass long) (mass short) ?_ d⟩
  intro x y xy; simp only [mix, sum_div, mul_div_assoc]
  exact sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left ((h j).2 xy) zero_le)

end MathlibExt.Probability.HeatBathCensoring
