/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteIroning
public import MathlibExt.Analysis.Convex.LinearProgrammingFiniteIndices
public import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Revenue is at most virtual welfare under a flow

Each bidder `i` of a Bayesian auction has a finite set `T i` of types; type `t` values item `j` at
`v i t j`, and has prior weight `f i t > 0`. A mechanism is given by its interim allocation
`π i t j`, the allocation of item `j` to bidder `i` when reporting `t`, and its interim payment
`p i t`. A null report `∅` (`none : Option (T i)`), with allocation and payment `0`,
stands for not participating. The mechanism is BIC and BIR when every type weakly prefers its
truthful report to every report in `T i ∪ {∅}` (`IsBICAndBIR`).

A flow for bidder `i` is a nonnegative `λ i t r` for `t ∈ T i`, `r ∈ T i ∪ {∅}`, conserved at every
type in the network where a source sends `f i t` into each type `t` and `∅` is the sink
(`IsFlow`). Its virtual values are
`Φ i t j = v i t j - (1 / f i t) ∑_s λ i s t (v i s j - v i t j)` (`flowVirtualValue`).

## Main results

In the namespace `MathlibExt.GameTheory.MechanismDesign.FlowVirtualWelfare`:

* `sum_mul_flowVirtualValue_eq`: for one bidder, the virtual welfare weighted by `f` is the
  revenue weighted by `f` plus `∑_{t,r} λ t r` times the slack of the constraint "`t` does not
  prefer `r`", for every interim allocation and payment.
* `revenue_le_virtualWelfare`: for a BIC and BIR mechanism and flows `λ`, revenue is at most the
  virtual welfare of its allocation, with equality if and only if every constraint carrying
  positive flow binds; so every upper bound of the virtual welfare over a set of allocations
  containing the mechanism's bounds its revenue.
* `exists_isFlow_revenue_eq_virtualWelfare`: if the feasible interim allocations form a polytope
  that contains `0` and has entries at most `1`, there are flows and a revenue-optimal BIC and BIR
  mechanism whose revenue equals the virtual welfare of its allocation, which maximizes that
  virtual welfare over the polytope.
* `isFlow_canonicalFlow` and `exists_isFlow_flowVirtualValue_eq_ironedSlope`: for one item and a
  finite prior, the canonical flow, from each value to the next lower one, has the discrete
  virtual values `SingleParameter.FiniteValuePrior.rawSlope` as virtual values, and adding cycles
  between adjacent values gives the ironed virtual values
  `SingleParameter.FiniteValuePrior.ironedSlope`.

## Implementation notes

* Cai, Devanur and Weinberg take `f i` to be the prior's probabilities, with independent bidders;
  here `f i` may be any positive weights, and independence enters only through the meaning of the
  interim quantities, which are given directly. Their types are value vectors; here `v i` may be
  any function on `T i`.
* The bound needs neither feasibility of `π` nor signs of payments: it is the weak duality of the
  revenue linear program, an identity between finite sums. Flow conservation makes the payments
  cancel.
* For the optimal flows, the revenue linear program has a column for each allocation entry and
  for the positive and negative parts of each payment, and a row for each incentive constraint
  and each row of the polytope. On the payment columns, dual feasibility is flow conservation; on
  the allocation columns, it bounds the weighted virtual values by the polytope rows' multipliers.
  Strong duality,
  `MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality_of_fintype`, gives an
  optimal pair. Cai, Devanur and Weinberg dualize only the incentive constraints (their
  Figure 2) and keep `π` in the set `P(F, D)` of feasible interim allocations, which is closed and
  convex and whose entries are probabilities. With finitely many types and feasible outcomes it is
  a polytope, the image of a simplex under a linear map. The theorem allows any polytope that
  contains `0` and lies in `[0, 1]`.
* Compare the modules `MathlibExt.GameTheory.MechanismDesign.FiniteRevenueProgram` and
  `MathlibExt.GameTheory.MechanismDesign.FiniteRevenueCertificate`, which also cite Figures 1
  and 2 of Cai, Devanur and Weinberg. They build the revenue program over lotteries of explicit
  ex-post outcomes, for any joint prior, with dual upper certificates, and `FiniteRevenueProgram`
  constructs the primal rows, not the partial dual of Figure 2. This module works with interim
  allocations and payments and dualizes the incentive constraints as Figure 2 does: the flows are
  the multipliers, and the flow virtual values the coefficients of the resulting objective.
* For one item, Cai, Devanur and Weinberg build the ironed flow by adding cycles one adjacent pair
  at a time (Lemma 17 and Corollary 18), with ironed virtual values given by their ironing
  procedure (Definition 8). Here the ironed virtual values are the slopes of the least concave
  majorant `C` of the revenue curve `R` in the tail probability, and the cycle between adjacent
  values `k` and `k + 1` carries `(C - R)(q) / (v (k + 1) - v k)`, where `q` is the probability of
  a value at least `v (k + 1)`.
* The ironed virtual values of Definition 8 are these slopes; the following argument is informal
  and not formalized here. With masses `m k`, tail probabilities `q k` and knots `R k = v k q k`
  of the revenue curve, Definition 7 gives `m k φ k = R k - R (k + 1)` (their Observation 10). So
  the average `a([v a, v b])` of Definition 8 telescopes to `(R a - R (b + 1)) / (q a - q (b + 1))`,
  the slope of a chord of the revenue curve. Starting from the knot of tail probability `0`, each
  step of Definition 8 picks a steepest chord to a knot of larger tail probability, and this
  traces the least concave majorant `C`; on each ironed interval the slope of `C` is the average
  of Definition 8.

## References

* Y. Cai, N. R. Devanur and S. M. Weinberg, *A Duality-Based Unified Approach to Bayesian
  Mechanism Design*, STOC 2016; SIAM J. Comput. 50(3) (2021), numbering of arXiv:1812.01577v1
  (the version read): §2, "Reduced Forms"; §3, Figures 1 and 2, Definition 2, Lemma 4,
  Definition 5 and Theorem 6; §4, Definitions 7 and 8, Lemma 15, Lemma 17 and Corollary 18.
-/

@[expose] public section

open Finset

namespace MathlibExt.GameTheory.MechanismDesign.FlowVirtualWelfare

section Bidder

variable {T κ : Type*} [Fintype T] [Fintype κ]

/-- **Utility of a report.** For a bidder with a finite set $T$ of types, whose type $t$ values
item $j$ at $v(t, j)$, facing the interim allocation $\pi$ and interim payment $p$, the utility
of type $t$ reporting $r$ is $\sum_j \pi(r, j)\, v(t, j) - p(r)$ for $r \in T$, and $0$ for
the null report $\varnothing$, whose allocation and payment are $0$.

Source: introduced here, for the utilities in the incentive constraints of Y. Cai, N. R. Devanur
and S. M. Weinberg, STOC 2016; SIAM J. Comput. 50(3) (2021), numbering of arXiv:1812.01577v1
(the version read): §3, the null type and Figure 1, which are stated there as
$\pi_i(t'_i) \cdot t_i - p_i(t'_i)$ for a unit-demand or additive bidder whose type
$t_i$ is its vector of item values. -/
def reportUtility (v π : T → κ → ℝ) (p : T → ℝ) (t : T) : Option T → ℝ
  | none => 0
  | some r => ∑ j, π r j * v t j - p r

/-- **Bayesian incentive compatibility and individual rationality, in interim form.** Every type
$t$ in the finite set $T$ of types weakly prefers its truthful report to every report
$r \in T \cup \{\varnothing\}$: $U(t, r) \le U(t, t)$, where $U(t, r)$ is the utility of type
$t$ reporting $r$ under the values $v$, the interim allocation $\pi$ and interim payment $p$
(`reportUtility`).

Source: introduced here, for the BIC and BIR constraints of Y. Cai, N. R. Devanur and
S. M. Weinberg, STOC 2016; SIAM J. Comput. 50(3) (2021), numbering of arXiv:1812.01577v1 (the
version read): §3, Figure 1, which are stated there for unit-demand or additive bidders with
finite sets of value-vector types and the null type $\varnothing$, with
$\pi_i(\varnothing) = 0$ and $p_i(\varnothing) = 0$. -/
def IsBICAndBIR (v π : T → κ → ℝ) (p : T → ℝ) : Prop :=
  ∀ (t : T) (r : Option T), reportUtility v π p t r ≤ reportUtility v π p t (some t)

/-- **Flow.** For weights $f$ on a finite set $T$ of types, $\lambda$ is a flow if
$\lambda(t, r) \ge 0$ for all $t \in T$ and $r \in T \cup \{\varnothing\}$, and at every
type $t$ the inflow $f(t) + \sum_s \lambda(s, t)$ equals the outflow $\sum_r \lambda(t, r)$:
flow is conserved in the network where a source sends $f(t)$ into each type $t$, each type $t$
sends $\lambda(t, r)$ to $r$, and $\varnothing$ is the sink.

Source: introduced here, for the flows of Y. Cai, N. R. Devanur and S. M. Weinberg, STOC 2016;
SIAM J. Comput. 50(3) (2021), numbering of arXiv:1812.01577v1 (the version read): §3, Lemma 4,
which are stated there for the probabilities $f_i(t_i)$ of the finitely many value-vector types
of independent unit-demand or additive bidders. -/
def IsFlow (f : T → ℝ) (lam : T → Option T → ℝ) : Prop :=
  (∀ t r, 0 ≤ lam t r) ∧ ∀ t, f t + ∑ s, lam s (some t) = ∑ r, lam t r

/-- **Virtual value of a flow.** For values $v$, weights $f$ and a flow $\lambda$ on a finite
set $T$ of types, the virtual value of type $t$ for item $j$ is
$\Phi(t, j) = v(t, j) - \frac{1}{f(t)} \sum_{s \in T} \lambda(s, t)\,(v(s, j) - v(t, j))$,
with $1/0$ read as $0$.

Source: introduced here, for the virtual value functions of Y. Cai, N. R. Devanur and
S. M. Weinberg, STOC 2016; SIAM J. Comput. 50(3) (2021), numbering of arXiv:1812.01577v1 (the
version read): §3, Definition 5, which are stated there for a flow and the positive
probabilities $f_i(t_i)$ of the finitely many value-vector types of independent unit-demand or
additive bidders. -/
noncomputable def flowVirtualValue (v : T → κ → ℝ) (f : T → ℝ) (lam : T → Option T → ℝ) (t : T)
    (j : κ) : ℝ :=
  v t j - (f t)⁻¹ * ∑ s, lam s (some t) * (v s j - v t j)

/-- **The Lagrangian identity for one bidder.** Let `f` be nonzero weights on the finite set `T` of
types and `λ` conserve flow at every type: `f t + ∑_s λ s t = ∑_r λ t r`. Then for all values `v`,
interim allocations `π` and interim payments `p`,
`∑_t f t ∑_j π t j Φ t j = ∑_t f t p t + ∑_t ∑_r λ t r (U(t, t) - U(t, r))`,
where `Φ` are the virtual values of `λ` and `U(t, r) = reportUtility v π p t r` is the utility of
type `t` reporting `r ∈ T ∪ {∅}`.

Cai, Devanur and Weinberg write this identity for the probabilities of the types and a flow.

Source: Y. Cai, N. R. Devanur and S. M. Weinberg, STOC 2016; SIAM J. Comput. 50(3) (2021),
numbering of arXiv:1812.01577v1 (the version read): §3, Definition 2, Eqs. (1) and (2), and the
proof of Theorem 6. -/
theorem sum_mul_flowVirtualValue_eq {v : T → κ → ℝ} {f : T → ℝ} {lam : T → Option T → ℝ}
    (hf : ∀ t, f t ≠ 0) (hlam : ∀ t, f t + ∑ s, lam s (some t) = ∑ r, lam t r)
    (π : T → κ → ℝ) (p : T → ℝ) :
    ∑ t, f t * ∑ j, π t j * flowVirtualValue v f lam t j =
      ∑ t, f t * p t +
        ∑ t, ∑ r, lam t r * (reportUtility v π p t (some t) - reportUtility v π p t r) := by
  set g : T → ℝ := fun t => reportUtility v π p t (some t) with hg
  set U : T → T → ℝ := fun s t => reportUtility v π p s (some t) with hU
  -- The virtual welfare of one type.
  have hL : ∀ t, f t * ∑ j, π t j * flowVirtualValue v f lam t j =
      f t * (g t + p t) - ∑ s, lam s (some t) * (U s t - g t) := by
    intro t
    have h1 : ∑ j, π t j * flowVirtualValue v f lam t j =
        ∑ j, π t j * v t j - (f t)⁻¹ * ∑ j, π t j * ∑ s, lam s (some t) * (v s j - v t j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [flowVirtualValue]
      ring
    have h2 : ∑ j, π t j * ∑ s, lam s (some t) * (v s j - v t j) =
        ∑ s, lam s (some t) * (U s t - g t) := by
      have hdiff : ∀ s, U s t - g t = ∑ j, π t j * (v s j - v t j) := by
        intro s
        simp only [hU, hg, reportUtility, mul_sub, Finset.sum_sub_distrib]
        ring
      simp only [hdiff, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring
    have h3 : ∑ j, π t j * v t j = g t + p t := by
      simp only [hg, reportUtility]
      ring
    rw [h1, h2, h3, mul_sub, ← mul_assoc, mul_inv_cancel₀ (hf t), one_mul]
  have hnone : ∀ t, ∑ r, lam t r * reportUtility v π p t r = ∑ s, lam t (some s) * U t s := by
    intro t
    rw [Fintype.sum_option]
    simp [hU, reportUtility]
  have hswap : ∑ t, ∑ s, lam s (some t) * U s t = ∑ t, ∑ s, lam t (some s) * U t s :=
    Finset.sum_comm
  calc ∑ t, f t * ∑ j, π t j * flowVirtualValue v f lam t j
      = ∑ t, (f t * (g t + p t) - ∑ s, lam s (some t) * (U s t - g t)) :=
        Finset.sum_congr rfl fun t _ => hL t
    _ = ∑ t, f t * p t + ∑ t, (f t + ∑ s, lam s (some t)) * g t -
          ∑ t, ∑ s, lam s (some t) * U s t := by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_add, add_mul, Finset.sum_add_distrib,
          Finset.sum_mul]
        ring
    _ = ∑ t, f t * p t + ∑ t, (∑ r, lam t r) * g t - ∑ t, ∑ s, lam t (some s) * U t s := by
        rw [hswap]
        simp only [hlam]
    _ = ∑ t, f t * p t +
          ∑ t, ∑ r, lam t r * (reportUtility v π p t (some t) - reportUtility v π p t r) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hnone, Finset.sum_mul]
        ring

end Bidder

section Auction

variable {ι : Type*} [Fintype ι] {T : ι → Type*} [∀ i, Fintype (T i)] {κ : Type*} [Fintype κ]

/-- **Revenue.** For weights $f_i(t)$ on the types $t$ of each bidder $i$ and interim payments
$p_i(t)$, the revenue is $\sum_i \sum_t f_i(t)\, p_i(t)$.

Source: introduced here, for the expected revenue of Y. Cai, N. R. Devanur and S. M. Weinberg,
STOC 2016; SIAM J. Comput. 50(3) (2021), numbering of arXiv:1812.01577v1 (the version read):
§3, the objective of Figure 1, which is stated there as an expectation over the independent
value-vector types of the bidders, $f_i(t_i)$ being their probabilities. -/
def revenue (f p : ∀ i, T i → ℝ) : ℝ :=
  ∑ i, ∑ t, f i t * p i t

/-- **Virtual welfare.** For values $v_i(t, j)$ of item $j$ to type $t$ of bidder $i$, weights
$f_i(t)$, flows $\lambda_i$ and an interim allocation $\pi_i(t, j)$, the virtual welfare
of $\pi$ is $\sum_i \sum_t f_i(t) \sum_j \pi_i(t, j)\, \Phi_i(t, j)$, where $\Phi_i$ are the
virtual values of $\lambda_i$.

Source: introduced here, for the expected virtual welfare of Y. Cai, N. R. Devanur and
S. M. Weinberg, STOC 2016; SIAM J. Comput. 50(3) (2021), numbering of arXiv:1812.01577v1 (the
version read): §3, Theorem 6, which is stated there as an expectation over the independent
value-vector types of the bidders, $f_i(t_i)$ being their probabilities. -/
noncomputable def virtualWelfare (v : ∀ i, T i → κ → ℝ) (f : ∀ i, T i → ℝ)
    (lam : ∀ i, T i → Option (T i) → ℝ) (π : ∀ i, T i → κ → ℝ) : ℝ :=
  ∑ i, ∑ t, f i t * ∑ j, π i t j * flowVirtualValue (v i) (f i) (lam i) t j

/-- **Revenue is at most virtual welfare.** Let each bidder `i` have a finite set `T i` of types
with positive weights `f i t`, values `v i t j` for the items `j`, and a flow `λ i`. Let the
interim allocation `π` and interim payment `p` be BIC and BIR: every type of every bidder weakly
prefers its truthful report to every report in `T i ∪ {∅}`. Then:
1. the revenue `∑_i ∑_t f i t p i t` is at most the virtual welfare
   `∑_i ∑_t f i t ∑_j π i t j Φ i t j`, where `Φ i` are the virtual values of `λ i`;
2. equality holds if and only if every constraint carrying positive flow binds: whenever
   `λ i t r > 0`, type `t` of bidder `i` is indifferent between reporting `t` and `r`;
3. for every set `F` of interim allocations containing `π` and every `c` with
   `∑_i ∑_t f i t ∑_j π' i t j Φ i t j ≤ c` for all `π' ∈ F`, the revenue is at most `c`.

Cai, Devanur and Weinberg take the types to be value vectors, `f i` the probabilities of
independent types and `F` the set of feasible interim allocations.

Source: Y. Cai, N. R. Devanur and S. M. Weinberg, STOC 2016; SIAM J. Comput. 50(3) (2021),
numbering of arXiv:1812.01577v1 (the version read): §3, Lemma 4, Definition 5 and Theorem 6. -/
theorem revenue_le_virtualWelfare {v : ∀ i, T i → κ → ℝ} {f : ∀ i, T i → ℝ}
    (hf : ∀ i t, 0 < f i t) {lam : ∀ i, T i → Option (T i) → ℝ}
    (hlam : ∀ i, IsFlow (f i) (lam i)) {π : ∀ i, T i → κ → ℝ} {p : ∀ i, T i → ℝ}
    (hM : ∀ i, IsBICAndBIR (v i) (π i) (p i)) :
    revenue f p ≤ virtualWelfare v f lam π ∧
      (revenue f p = virtualWelfare v f lam π ↔ ∀ i t r, 0 < lam i t r →
        reportUtility (v i) (π i) (p i) t r = reportUtility (v i) (π i) (p i) t (some t)) ∧
      ∀ (F : Set (∀ i, T i → κ → ℝ)) (c : ℝ), π ∈ F →
        (∀ π' ∈ F, virtualWelfare v f lam π' ≤ c) → revenue f p ≤ c := by
  set S : ∀ i, T i → Option (T i) → ℝ := fun i t r => lam i t r *
    (reportUtility (v i) (π i) (p i) t (some t) - reportUtility (v i) (π i) (p i) t r) with hSdef
  have hS : ∀ i t r, 0 ≤ S i t r := fun i t r =>
    mul_nonneg ((hlam i).1 t r) (sub_nonneg.mpr (hM i t r))
  have hid : virtualWelfare v f lam π = revenue f p + ∑ i, ∑ t, ∑ r, S i t r := by
    simp only [virtualWelfare, revenue, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_add_distrib]
    exact sum_mul_flowVirtualValue_eq (v := v i) (fun t => (hf i t).ne') (hlam i).2 (π i) (p i)
  have hnonneg : 0 ≤ ∑ i, ∑ t, ∑ r, S i t r :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun r _ => hS i t r
  have hle : revenue f p ≤ virtualWelfare v f lam π := by
    rw [hid]
    linarith
  refine ⟨hle, ?_, fun F c hπ hc => hle.trans (hc π hπ)⟩
  rw [hid]
  constructor
  · intro heq i t r hpos
    have h0 : ∑ i, ∑ t, ∑ r, S i t r = 0 := by linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun t _ =>
      Finset.sum_nonneg fun r _ => hS i t r).mp h0 i (Finset.mem_univ i)
    have ht := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => Finset.sum_nonneg fun r _ =>
      hS i t r).mp hi t (Finset.mem_univ t)
    have hr := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hS i t r).mp ht r (Finset.mem_univ r)
    rcases mul_eq_zero.mp hr with h | h
    · exact absurd h hpos.ne'
    · linarith
  · intro hbind
    have h0 : ∑ i, ∑ t, ∑ r, S i t r = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun r _ => by
        rcases ((hlam i).1 t r).lt_or_eq with h | h
        · simp only [hSdef, hbind i t r h, sub_self, mul_zero]
        · simp only [hSdef, ← h, zero_mul]
    linarith

end Auction

section OptimalFlow

open Matrix

variable {ι : Type*} [Fintype ι] {T : ι → Type*} [∀ i, Fintype (T i)] {κ : Type*} [Fintype κ]
variable [DecidableEq ι] [∀ i, DecidableEq (T i)] {K : Type*} [Fintype K]

/-- The indicator of the report `r` of bidder `i` at the bidder-type pair `a`. -/
private def repInd (i : ι) (r : Option (T i)) (a : Σ i, T i) : ℝ :=
  Option.elim r 0 fun s => if a = ⟨i, s⟩ then 1 else 0

/-- The constraint matrix of the revenue linear program: a row for each constraint "`t` does
not prefer `r`" and for each row of `G`; a column for each allocation entry and for the positive
and negative parts of each payment. -/
private noncomputable def lpMatrix (v : ∀ i, T i → κ → ℝ) (G : K → ∀ i, T i → κ → ℝ) :
    Matrix ((Σ i, T i × Option (T i)) ⊕ K) (((Σ i, T i) × κ) ⊕ ((Σ i, T i) ⊕ (Σ i, T i))) ℝ :=
  Matrix.of fun row col => match row, col with
    | Sum.inl ⟨i, (t, r)⟩, Sum.inl (a, j) =>
        v i t j * (repInd i r a - if a = ⟨i, t⟩ then 1 else 0)
    | Sum.inl ⟨i, (t, r)⟩, Sum.inr (Sum.inl a) => (if a = ⟨i, t⟩ then 1 else 0) - repInd i r a
    | Sum.inl ⟨i, (t, r)⟩, Sum.inr (Sum.inr a) => repInd i r a - if a = ⟨i, t⟩ then 1 else 0
    | Sum.inr k, Sum.inl (a, j) => G k a.1 a.2 j
    | Sum.inr _, Sum.inr _ => 0

/-- The allocation encoded by a column vector. -/
private def lpAlloc (x : ((Σ i, T i) × κ) ⊕ ((Σ i, T i) ⊕ (Σ i, T i)) → ℝ) :
    ∀ i, T i → κ → ℝ :=
  fun i t j => x (Sum.inl (⟨i, t⟩, j))

/-- The payment encoded by a column vector. -/
private def lpPay (x : ((Σ i, T i) × κ) ⊕ ((Σ i, T i) ⊕ (Σ i, T i)) → ℝ) : ∀ i, T i → ℝ :=
  fun i t => x (Sum.inr (Sum.inl ⟨i, t⟩)) - x (Sum.inr (Sum.inr ⟨i, t⟩))

private theorem sum_sigma_ite_eq (F : (Σ i, T i) → ℝ) (a : Σ i, T i) :
    ∑ i, ∑ t : T i, (if a = ⟨i, t⟩ then F ⟨i, t⟩ else 0) = F a := by
  rw [← Fintype.sum_sigma (fun b : Σ i, T i => if a = b then F b else 0)]
  simp

omit [Fintype K] in
private theorem lpMatrix_mulVec_inl (v : ∀ i, T i → κ → ℝ) (G : K → ∀ i, T i → κ → ℝ)
    (x : ((Σ i, T i) × κ) ⊕ ((Σ i, T i) ⊕ (Σ i, T i)) → ℝ) (i : ι) (t : T i) (r : Option (T i)) :
    (lpMatrix v G *ᵥ x) (Sum.inl ⟨i, (t, r)⟩) =
      reportUtility (v i) (lpAlloc x i) (lpPay x i) t r -
        reportUtility (v i) (lpAlloc x i) (lpPay x i) t (some t) := by
  cases r with
  | none =>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, lpMatrix,
      repInd, reportUtility, lpAlloc, lpPay, ite_mul, Finset.sum_neg_distrib, mul_comm (v i t _)]
    ring
  | some s =>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, lpMatrix,
      Matrix.of_apply, repInd, Option.elim, reportUtility, lpAlloc, lpPay]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite, mul_one, mul_zero,
      one_mul, zero_mul]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, mul_comm (v i t _)]
    ring

omit [Fintype K] in
private theorem lpMatrix_mulVec_inr (v : ∀ i, T i → κ → ℝ) (G : K → ∀ i, T i → κ → ℝ)
    (x : ((Σ i, T i) × κ) ⊕ ((Σ i, T i) ⊕ (Σ i, T i)) → ℝ) (k : K) :
    (lpMatrix v G *ᵥ x) (Sum.inr k) = ∑ i, ∑ t, ∑ j, G k i t j * lpAlloc x i t j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, lpMatrix,
    Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, lpAlloc]
  rw [Fintype.sum_sigma (fun a : Σ i, T i => ∑ j, G k a.1 a.2 j * x (Sum.inl (a, j)))]


/-- The objective of the revenue program: the weights on the positive parts of the payments,
minus the weights on their negative parts. -/
private def lpObj (f : ∀ i, T i → ℝ) : ((Σ i, T i) × κ) ⊕ ((Σ i, T i) ⊕ (Σ i, T i)) → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl a) => f a.1 a.2
  | Sum.inr (Sum.inr a) => -f a.1 a.2

/-- The right-hand side of the revenue program. -/
private def lpRhs (h : K → ℝ) : (Σ i, T i × Option (T i)) ⊕ K → ℝ
  | Sum.inl _ => 0
  | Sum.inr k => h k

/-- The flows encoded by a dual vector. -/
private def lpFlow (y : (Σ i, T i × Option (T i)) ⊕ K → ℝ) : ∀ i, T i → Option (T i) → ℝ :=
  fun i t r => y (Sum.inl ⟨i, (t, r)⟩)

omit [DecidableEq ι] [∀ i, DecidableEq (T i)] in
private theorem lpObj_dotProduct (f : ∀ i, T i → ℝ)
    (x : ((Σ i, T i) × κ) ⊕ ((Σ i, T i) ⊕ (Σ i, T i)) → ℝ) :
    lpObj f ⬝ᵥ x = revenue f (lpPay x) := by
  simp only [dotProduct, Fintype.sum_sum_type, lpObj, zero_mul, Finset.sum_const_zero, zero_add,
    revenue, lpPay, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  rw [Fintype.sum_sigma (fun a : Σ i, T i => f a.1 a.2 * x (Sum.inr (Sum.inl a)) -
    f a.1 a.2 * x (Sum.inr (Sum.inr a)))]
  simp only [mul_sub, Finset.sum_sub_distrib]

omit [DecidableEq ι] [∀ i, DecidableEq (T i)] in
private theorem lpRhs_dotProduct (h : K → ℝ) (y : (Σ i, T i × Option (T i)) ⊕ K → ℝ) :
    lpRhs h ⬝ᵥ y = ∑ k, h k * y (Sum.inr k) := by
  simp [dotProduct, Fintype.sum_sum_type, lpRhs]

omit [Fintype κ] in
private theorem lpMatrix_transpose_mulVec_payPos (v : ∀ i, T i → κ → ℝ)
    (G : K → ∀ i, T i → κ → ℝ) (y : (Σ i, T i × Option (T i)) ⊕ K → ℝ) (i : ι) (s : T i) :
    ((lpMatrix v G)ᵀ *ᵥ y) (Sum.inr (Sum.inl ⟨i, s⟩)) =
      ∑ r, lpFlow y i s r - ∑ t, lpFlow y i t (some s) := by
  rw [Matrix.mulVec_transpose]
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, lpMatrix, Matrix.of_apply,
    mul_zero, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  congr 1
  · exact Eq.trans
      (Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun t _ =>
        (Finset.sum_ite_irrel _ _ _ _).trans (if_congr Iff.rfl rfl Finset.sum_const_zero))
      (sum_sigma_ite_eq (fun a => ∑ r, lpFlow y a.1 a.2 r) ⟨i, s⟩)
  · simp only [repInd, Fintype.sum_option, Option.elim, mul_zero, zero_add, mul_ite, mul_one]
    rw [Finset.sum_congr rfl fun i' _ => Finset.sum_comm]
    exact Eq.trans
      (Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun t _ =>
        (Finset.sum_ite_irrel _ _ _ _).trans (if_congr Iff.rfl rfl Finset.sum_const_zero))
      (sum_sigma_ite_eq (fun a => ∑ t, lpFlow y a.1 t (some a.2)) ⟨i, s⟩)

omit [Fintype κ] in
private theorem lpMatrix_transpose_mulVec_payNeg (v : ∀ i, T i → κ → ℝ)
    (G : K → ∀ i, T i → κ → ℝ) (y : (Σ i, T i × Option (T i)) ⊕ K → ℝ) (i : ι) (s : T i) :
    ((lpMatrix v G)ᵀ *ᵥ y) (Sum.inr (Sum.inr ⟨i, s⟩)) =
      ∑ t, lpFlow y i t (some s) - ∑ r, lpFlow y i s r := by
  have h := lpMatrix_transpose_mulVec_payPos v G y i s
  rw [Matrix.mulVec_transpose] at h ⊢
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, lpMatrix, Matrix.of_apply,
    mul_zero, Finset.sum_const_zero, add_zero] at h ⊢
  rw [← neg_sub, ← h, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype κ] in
private theorem lpMatrix_transpose_mulVec_alloc (v : ∀ i, T i → κ → ℝ)
    (G : K → ∀ i, T i → κ → ℝ) (y : (Σ i, T i × Option (T i)) ⊕ K → ℝ) (i : ι) (s : T i)
    (j : κ) :
    ((lpMatrix v G)ᵀ *ᵥ y) (Sum.inl (⟨i, s⟩, j)) =
      ∑ t, lpFlow y i t (some s) * v i t j - ∑ r, lpFlow y i s r * v i s j +
        ∑ k, G k i s j * y (Sum.inr k) := by
  rw [Matrix.mulVec_transpose]
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, lpMatrix, Matrix.of_apply]
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · congr 1
    · simp only [repInd, Fintype.sum_option, Option.elim, mul_zero, zero_add]
      rw [Finset.sum_congr rfl fun i' _ => Finset.sum_comm]
      refine Eq.trans (Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun t _ => ?_)
        (sum_sigma_ite_eq (fun a => ∑ t, lpFlow y a.1 t (some a.2) * v a.1 t j) ⟨i, s⟩)
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, lpFlow]
    · refine Eq.trans (Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun t _ => ?_)
        (sum_sigma_ite_eq (fun a => ∑ r, lpFlow y a.1 a.2 r * v a.1 a.2 j) ⟨i, s⟩)
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, lpFlow]
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _

omit [DecidableEq ι] [∀ i, DecidableEq (T i)] [Fintype K] in
/-- **An optimal flow attains the optimal revenue.** Let each bidder `i` have a finite set `T i`
of types with positive weights `f i t` and values `v i t j` for the items `j`. Let the feasible
interim allocations form the polytope `P` of the `π ≥ 0` with
`∑_i ∑_t ∑_j G k i t j π i t j ≤ h k` for every `k` in a finite set, where `h ≥ 0` and every
`π ∈ P` has entries at most `1`. Then there are flows `λ` and a BIC and BIR mechanism `(π, p)`
with `π ∈ P` such that:
1. `(π, p)` has the largest revenue `∑_i ∑_t f i t p i t` among the BIC and BIR mechanisms with
   allocation in `P`;
2. its revenue equals the virtual welfare `∑_i ∑_t f i t ∑_j π i t j Φ i t j` of `π`, where `Φ i`
   are the virtual values of `λ i`;
3. `π` maximizes this virtual welfare over `P`.

Cai, Devanur and Weinberg take the types to be value vectors, `f i` the probabilities of
independent types and `P` the set of feasible interim allocations.

Source: Y. Cai, N. R. Devanur and S. M. Weinberg, STOC 2016; SIAM J. Comput. 50(3) (2021),
numbering of arXiv:1812.01577v1 (the version read): §3, Figures 1 and 2, and Theorem 6. -/
theorem exists_isFlow_revenue_eq_virtualWelfare [Finite K] (v : ∀ i, T i → κ → ℝ)
    {f : ∀ i, T i → ℝ}
    (hf : ∀ i t, 0 < f i t) (G : K → ∀ i, T i → κ → ℝ) (h : K → ℝ) (hh : ∀ k, 0 ≤ h k)
    (hP : ∀ π : ∀ i, T i → κ → ℝ, (∀ i t j, 0 ≤ π i t j) →
      (∀ k, ∑ i, ∑ t, ∑ j, G k i t j * π i t j ≤ h k) → ∀ i t j, π i t j ≤ 1) :
    ∃ (lam : ∀ i, T i → Option (T i) → ℝ) (π : ∀ i, T i → κ → ℝ) (p : ∀ i, T i → ℝ),
      (∀ i, IsFlow (f i) (lam i)) ∧
      ((∀ i t j, 0 ≤ π i t j) ∧ ∀ k, ∑ i, ∑ t, ∑ j, G k i t j * π i t j ≤ h k) ∧
      (∀ i, IsBICAndBIR (v i) (π i) (p i)) ∧
      (∀ (π' : ∀ i, T i → κ → ℝ) (p' : ∀ i, T i → ℝ),
        ((∀ i t j, 0 ≤ π' i t j) ∧ ∀ k, ∑ i, ∑ t, ∑ j, G k i t j * π' i t j ≤ h k) →
        (∀ i, IsBICAndBIR (v i) (π' i) (p' i)) → revenue f p' ≤ revenue f p) ∧
      revenue f p = virtualWelfare v f lam π ∧
      ∀ π' : ∀ i, T i → κ → ℝ,
        ((∀ i t j, 0 ≤ π' i t j) ∧ ∀ k, ∑ i, ∑ t, ∑ j, G k i t j * π' i t j ≤ h k) →
        virtualWelfare v f lam π' ≤ virtualWelfare v f lam π := by
  classical
  have := Fintype.ofFinite K
  -- A primal-feasible column vector is a BIC and BIR mechanism with allocation in `P`.
  have hdecode : ∀ x, (∀ col, 0 ≤ x col) → (∀ row, (lpMatrix v G *ᵥ x) row ≤ lpRhs h row) →
      ((∀ i t j, 0 ≤ lpAlloc x i t j) ∧
        ∀ k, ∑ i, ∑ t, ∑ j, G k i t j * lpAlloc x i t j ≤ h k) ∧
      ∀ i, IsBICAndBIR (v i) (lpAlloc x i) (lpPay x i) := by
    intro x hx hAx
    refine ⟨⟨fun i t j => hx _, fun k => ?_⟩, fun i t r => ?_⟩
    · have hk := hAx (Sum.inr k)
      rwa [lpMatrix_mulVec_inr] at hk
    · have hr := hAx (Sum.inl ⟨i, (t, r)⟩)
      rw [lpMatrix_mulVec_inl] at hr
      simp only [lpRhs] at hr
      linarith
  -- The flow sending each type's weight straight to `∅` has the values as virtual values.
  set lam0 : ∀ i, T i → Option (T i) → ℝ := fun i t r => Option.elim r (f i t) fun _ => 0
    with hlam0def
  have hlam0 : ∀ i, IsFlow (f i) (lam0 i) := fun i =>
    ⟨fun t r => by cases r <;> simp [hlam0def, (hf i t).le],
      fun t => by simp [hlam0def, Fintype.sum_option]⟩
  have hvv0 : ∀ i t j, flowVirtualValue (v i) (f i) (lam0 i) t j = v i t j := by
    intro i t j
    simp [flowVirtualValue, hlam0def]
  have hfeas : ∃ x, (∀ col, 0 ≤ x col) ∧ ∀ row, (lpMatrix v G *ᵥ x) row ≤ lpRhs h row := by
    refine ⟨0, fun _ => le_rfl, fun row => ?_⟩
    rw [Matrix.mulVec_zero]
    cases row with
    | inl _ => simp [lpRhs]
    | inr k => simpa [lpRhs] using hh k
  have hbdd : ∃ B, ∀ x, (∀ col, 0 ≤ x col) →
      (∀ row, (lpMatrix v G *ᵥ x) row ≤ lpRhs h row) → lpObj f ⬝ᵥ x ≤ B := by
    refine ⟨∑ i, ∑ t, f i t * ∑ j, |v i t j|, fun x hx hAx => ?_⟩
    obtain ⟨⟨hπ0, hπG⟩, hBIC⟩ := hdecode x hx hAx
    have hπ1 := hP _ hπ0 hπG
    rw [lpObj_dotProduct]
    refine (revenue_le_virtualWelfare hf hlam0 hBIC).1.trans ?_
    simp only [virtualWelfare, hvv0]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ => ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (hf i t).le
    calc lpAlloc x i t j * v i t j ≤ |lpAlloc x i t j * v i t j| := le_abs_self _
      _ = lpAlloc x i t j * |v i t j| := by rw [abs_mul, abs_of_nonneg (hπ0 i t j)]
      _ ≤ 1 * |v i t j| := mul_le_mul_of_nonneg_right (hπ1 i t j) (abs_nonneg _)
      _ = |v i t j| := one_mul _
  obtain ⟨x, y, hx, hAx, hy, hAty, hobj⟩ :=
    MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality_of_fintype
      (lpMatrix v G) (lpRhs h) (lpObj f) hfeas hbdd
  obtain ⟨hπmem, hBIC⟩ := hdecode x hx hAx
  -- The dual multipliers of the incentive constraints form flows.
  have hcons : ∀ i s, f i s + ∑ t, lpFlow y i t (some s) = ∑ r, lpFlow y i s r := by
    intro i s
    have h1 := hAty (Sum.inr (Sum.inl ⟨i, s⟩))
    have h2 := hAty (Sum.inr (Sum.inr ⟨i, s⟩))
    rw [lpMatrix_transpose_mulVec_payPos] at h1
    rw [lpMatrix_transpose_mulVec_payNeg] at h2
    simp only [lpObj] at h1 h2
    linarith
  have hflow : ∀ i, IsFlow (f i) (lpFlow y i) := fun i => ⟨fun t r => hy _, fun s => hcons i s⟩
  -- The weighted virtual values are at most the multipliers of the polytope's rows.
  have hcoef : ∀ i s j, f i s * flowVirtualValue (v i) (f i) (lpFlow y i) s j ≤
      ∑ k, G k i s j * y (Sum.inr k) := by
    intro i s j
    have h3 := hAty (Sum.inl (⟨i, s⟩, j))
    rw [lpMatrix_transpose_mulVec_alloc] at h3
    simp only [lpObj] at h3
    have hfv : f i s * flowVirtualValue (v i) (f i) (lpFlow y i) s j =
        (∑ r, lpFlow y i s r) * v i s j - ∑ t, lpFlow y i t (some s) * v i t j := by
      rw [← hcons i s]
      simp only [flowVirtualValue, mul_sub, ← mul_assoc, mul_inv_cancel₀ (hf i s).ne', one_mul,
        Finset.mul_sum, Finset.sum_sub_distrib, add_mul, Finset.sum_mul]
      ring
    rw [hfv, Finset.sum_mul]
    linarith
  -- So the virtual welfare of every allocation in `P` is at most the dual objective.
  have hVW : ∀ π' : ∀ i, T i → κ → ℝ,
      ((∀ i t j, 0 ≤ π' i t j) ∧ ∀ k, ∑ i, ∑ t, ∑ j, G k i t j * π' i t j ≤ h k) →
      virtualWelfare v f (lpFlow y) π' ≤ lpRhs h ⬝ᵥ y := by
    rintro π' ⟨h0, hG⟩
    calc virtualWelfare v f (lpFlow y) π'
        = ∑ i, ∑ s, ∑ j, π' i s j * (f i s * flowVirtualValue (v i) (f i) (lpFlow y i) s j) := by
          simp only [virtualWelfare, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i, ∑ s, ∑ j, π' i s j * ∑ k, G k i s j * y (Sum.inr k) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hcoef i s j) (h0 i s j)
      _ = ∑ k, y (Sum.inr k) * ∑ i, ∑ s, ∑ j, G k i s j * π' i s j := by
          simp only [Finset.mul_sum]
          calc ∑ i, ∑ s, ∑ j, ∑ k, π' i s j * (G k i s j * y (Sum.inr k))
              = ∑ i, ∑ s, ∑ k, ∑ j, π' i s j * (G k i s j * y (Sum.inr k)) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => Finset.sum_comm
            _ = ∑ i, ∑ k, ∑ s, ∑ j, π' i s j * (G k i s j * y (Sum.inr k)) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ k, ∑ i, ∑ s, ∑ j, π' i s j * (G k i s j * y (Sum.inr k)) := Finset.sum_comm
            _ = ∑ k, ∑ i, ∑ s, ∑ j, y (Sum.inr k) * (G k i s j * π' i s j) :=
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
                  Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ k, y (Sum.inr k) * h k :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hG k) (hy _)
      _ = lpRhs h ⬝ᵥ y := by
          rw [lpRhs_dotProduct]
          exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hrev : revenue f (lpPay x) = lpRhs h ⬝ᵥ y := by
    rw [← lpObj_dotProduct]
    exact hobj
  refine ⟨lpFlow y, lpAlloc x, lpPay x, hflow, hπmem, hBIC, fun π' p' hπ' hBIC' => ?_, ?_,
    fun π' hπ' => ?_⟩
  · calc revenue f p' ≤ virtualWelfare v f (lpFlow y) π' :=
          (revenue_le_virtualWelfare hf hflow hBIC').1
      _ ≤ lpRhs h ⬝ᵥ y := hVW π' hπ'
      _ = revenue f (lpPay x) := hrev.symm
  · refine le_antisymm (revenue_le_virtualWelfare hf hflow hBIC).1 ?_
    rw [hrev]
    exact hVW _ hπmem
  · calc virtualWelfare v f (lpFlow y) π' ≤ lpRhs h ⬝ᵥ y := hVW π' hπ'
      _ = revenue f (lpPay x) := hrev.symm
      _ ≤ virtualWelfare v f (lpFlow y) (lpAlloc x) := (revenue_le_virtualWelfare hf hflow hBIC).1

end OptimalFlow

section SingleItem

open SingleParameter

variable {n : ℕ} (P : SingleParameter.FiniteValuePrior n)

private theorem sum_ite_succ_eq (F : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    ∑ s : Fin (n + 1), (if k.val + 1 = s.val then F s else 0) =
      if h : k.val + 1 < n + 1 then F ⟨k.val + 1, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k.val + 1, h⟩]
    · simp
    · intro s _ hs
      exact ite_eq_right_iff.mpr fun h' => (hs (Fin.ext h'.symm)).elim
    · simp
  · refine Finset.sum_eq_zero fun s _ => ?_
    exact ite_eq_right_iff.mpr fun h' => absurd (h' ▸ s.isLt) h

private theorem sum_ite_pred_eq (F : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    ∑ s : Fin (n + 1), (if s.val + 1 = k.val then F s else 0) =
      if h : 0 < k.val then F ⟨k.val - 1, by omega⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k.val - 1, by omega⟩]
    · simp only [ite_eq_left_iff]
      omega
    · intro s _ hs
      exact ite_eq_right_iff.mpr fun h' => (hs (Fin.ext (by simp; omega))).elim
    · simp
  · refine Finset.sum_eq_zero fun s _ => ?_
    exact ite_eq_right_iff.mpr fun h' => absurd (by omega : 0 < k.val) h

/-- **Canonical flow for one item.** For a finite prior $P$ with values $v_0 < \dots < v_n$ and
masses $m_k$, each value $k$ sends $q_k = \sum_{l \ge k} m_l$, the probability of a value at
least $v_k$, to the next lower value, and value $0$ sends it to $\varnothing$.

Source: Y. Cai, N. R. Devanur and S. M. Weinberg, STOC 2016; SIAM J. Comput. 50(3) (2021),
numbering of arXiv:1812.01577v1 (the version read): §4, Lemma 15. -/
noncomputable def canonicalFlow (k : Fin (n + 1)) : Option (Fin (n + 1)) → ℝ
  | none => if k.val = 0 then P.tailQuantile k.castSucc else 0
  | some s => if s.val + 1 = k.val then P.tailQuantile k.castSucc else 0

/-- The flow into a value from the next higher one is the probability of the higher values. -/
private theorem sum_canonicalFlow_some (k : Fin (n + 1)) :
    ∑ s, canonicalFlow P s (some k) = P.tailQuantile k.succ := by
  simp only [canonicalFlow]
  rw [sum_ite_succ_eq (fun s => P.tailQuantile s.castSucc) k]
  split_ifs with h
  · congr 1
  · have hk : k = Fin.last n := Fin.ext (by simp; omega)
    subst hk
    simp

/-- The flow out of a value is the probability of the values at least as high. -/
private theorem sum_canonicalFlow (k : Fin (n + 1)) :
    ∑ r, canonicalFlow P k r = P.tailQuantile k.castSucc := by
  rw [Fintype.sum_option]
  simp only [canonicalFlow]
  rw [sum_ite_pred_eq (fun _ => P.tailQuantile k.castSucc) k]
  by_cases h : k.val = 0
  · simp [h]
  · simp [h, Nat.pos_of_ne_zero h]

/-- **The canonical flow gives the discrete virtual values.** For a finite prior `P` with values
`v 0 < ⋯ < v n` and masses `m k`, the canonical flow is a flow for the weights `m`, and its virtual
values for one item are the discrete virtual values `φ k = v k - (v (k + 1) - v k) q (k + 1) / m k`
for `k < n`, and `φ n = v n`, where `q j` is the probability of a value at least `v j`.

Source: Y. Cai, N. R. Devanur and S. M. Weinberg, STOC 2016; SIAM J. Comput. 50(3) (2021),
numbering of arXiv:1812.01577v1 (the version read): §4, Definition 7 and Lemma 15. -/
theorem isFlow_canonicalFlow :
    IsFlow P.mass (canonicalFlow P) ∧
      ∀ k, flowVirtualValue (fun k (_ : Unit) => P.value k) P.mass (canonicalFlow P) k () =
        P.rawSlope k := by
  refine ⟨⟨fun k r => ?_, fun k => ?_⟩, fun k => ?_⟩
  · cases r with
    | none =>
      simp only [canonicalFlow]
      split_ifs
      · exact P.tailQuantile_nonneg _
      · exact le_rfl
    | some s =>
      simp only [canonicalFlow]
      split_ifs
      · exact P.tailQuantile_nonneg _
      · exact le_rfl
  · rw [sum_canonicalFlow_some P, sum_canonicalFlow P, ← P.tailQuantile_sub_tailQuantile_succ]
    ring
  · have hm := (P.mass_pos k).ne'
    have htail := P.tailQuantile_sub_tailQuantile_succ k
    simp only [flowVirtualValue, canonicalFlow, ite_mul, zero_mul]
    rw [sum_ite_succ_eq (fun s => P.tailQuantile s.castSucc * (P.value s - P.value k)) k]
    simp only [FiniteValuePrior.rawSlope, P.revenueKnot_castSucc]
    split_ifs with h
    · have hs : (⟨k.val + 1, h⟩ : Fin (n + 1)).castSucc = k.succ := Fin.ext (by simp)
      have hknot : P.revenueKnot k.succ = P.value ⟨k.val + 1, h⟩ * P.tailQuantile k.succ := by
        rw [← hs, P.revenueKnot_castSucc]
      rw [hs, hknot]
      field_simp
      linear_combination (-P.value k) * htail
    · have hk : k = Fin.last n := Fin.ext (by simp; omega)
      subst hk
      simp only [Fin.succ_last, FiniteValuePrior.tailQuantile_last, sub_zero,
        FiniteValuePrior.revenueKnot_last, mul_zero, sub_zero] at htail ⊢
      rw [htail]
      field_simp

/-- The gap `C (q j) - R (q j)` between the least concave majorant and the revenue curve at the
knot of tail probability `q j`. -/
private noncomputable def ironingGap (j : Fin (n + 2)) : ℝ :=
  P.ironingMajorant (P.tailQuantile j) - P.revenueKnot j

private theorem ironingGap_nonneg (j : Fin (n + 2)) : 0 ≤ ironingGap P j := by
  have h := P.le_ironingMajorant P.isRevenueCurve_revenueCurve (P.tailQuantile_mem_Icc j)
  rw [P.isRevenueCurve_revenueCurve.apply_tailQuantile j] at h
  simp only [ironingGap]
  linarith

private theorem ironingGap_zero : ironingGap P 0 = 0 := by
  simp only [ironingGap, FiniteValuePrior.tailQuantile_zero,
    P.isLeastConcaveMajorant_ironingMajorant.apply_one P.isRevenueCurve_revenueCurve, sub_self]

private theorem ironingGap_last : ironingGap P (Fin.last (n + 1)) = 0 := by
  simp only [ironingGap, FiniteValuePrior.tailQuantile_last, FiniteValuePrior.revenueKnot_last,
    P.isLeastConcaveMajorant_ironingMajorant.apply_zero P.isRevenueCurve_revenueCurve, sub_self]

/-- The cycle flow between adjacent values, in both directions. -/
private noncomputable def ironingCycle (k s : Fin (n + 1)) : ℝ :=
  if s.val + 1 = k.val then ironingGap P k.castSucc / (P.value k - P.value s)
  else if k.val + 1 = s.val then ironingGap P s.castSucc / (P.value s - P.value k) else 0

private theorem ironingCycle_comm (k s : Fin (n + 1)) :
    ironingCycle P k s = ironingCycle P s k := by
  simp only [ironingCycle]
  split_ifs <;> first | rfl | omega

private theorem ironingCycle_nonneg (k s : Fin (n + 1)) : 0 ≤ ironingCycle P k s := by
  simp only [ironingCycle]
  split_ifs with h1 h2
  · exact div_nonneg (ironingGap_nonneg P _)
      (sub_nonneg.mpr (P.strictMono_value.monotone (Fin.le_def.mpr (by omega))))
  · exact div_nonneg (ironingGap_nonneg P _)
      (sub_nonneg.mpr (P.strictMono_value.monotone (Fin.le_def.mpr (by omega))))
  · exact le_rfl

private theorem ironingCycle_mul (k s : Fin (n + 1)) :
    ironingCycle P s k * (P.value s - P.value k) =
      (if k.val + 1 = s.val then ironingGap P s.castSucc else 0) -
        (if s.val + 1 = k.val then ironingGap P k.castSucc else 0) := by
  simp only [ironingCycle]
  split_ifs with h1 h2 h3 <;> try omega
  · have : P.value k < P.value s := P.strictMono_value (Fin.lt_def.mpr (by omega))
    field_simp
    ring
  · have : P.value s < P.value k := P.strictMono_value (Fin.lt_def.mpr (by omega))
    have hne : P.value k - P.value s ≠ 0 := by linarith
    field_simp
    ring
  · ring

/-- The canonical flow with the cycles between adjacent values added. -/
private noncomputable def ironedFlow (k : Fin (n + 1)) : Option (Fin (n + 1)) → ℝ
  | none => canonicalFlow P k none
  | some s => canonicalFlow P k (some s) + ironingCycle P k s

/-- **Ironing by cycles recovers the ironed virtual values.** For a finite prior `P` with values
`v 0 < ⋯ < v n` and masses `m k`, there is a flow for the weights `m` whose virtual values for one
item are the ironed virtual values: the slopes of the least concave majorant of the revenue curve,
in the tail probability, between adjacent knots.

Cai, Devanur and Weinberg state this for the ironed virtual values of their ironing procedure
(Definition 8).

Source: Y. Cai, N. R. Devanur and S. M. Weinberg, STOC 2016; SIAM J. Comput. 50(3) (2021),
numbering of arXiv:1812.01577v1 (the version read): §4, Lemma 17 and Corollary 18. -/
theorem exists_isFlow_flowVirtualValue_eq_ironedSlope :
    ∃ lam : Fin (n + 1) → Option (Fin (n + 1)) → ℝ, IsFlow P.mass lam ∧
      ∀ k, flowVirtualValue (fun k (_ : Unit) => P.value k) P.mass lam k () = P.ironedSlope k := by
  obtain ⟨⟨hnn, hcons⟩, hΦ⟩ := isFlow_canonicalFlow P
  refine ⟨ironedFlow P, ⟨fun k r => ?_, fun k => ?_⟩, fun k => ?_⟩
  · cases r with
    | none => exact hnn k none
    | some s => exact add_nonneg (hnn k (some s)) (ironingCycle_nonneg P k s)
  · rw [Fintype.sum_option]
    simp only [ironedFlow, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun s _ => ironingCycle_comm P s k, ← add_assoc, hcons k,
      Fintype.sum_option]
    ring
  · have hm := (P.mass_pos k).ne'
    have hk := hΦ k
    have hraw := P.mass_mul_rawSlope k
    have htail := P.tailQuantile_sub_tailQuantile_succ k
    have hr : P.rawSlope k =
        (P.mass k)⁻¹ * (P.revenueKnot k.castSucc - P.revenueKnot k.succ) := by
      rw [← hraw, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]
    simp only [flowVirtualValue] at hk ⊢
    simp only [ironedFlow, add_mul, Finset.sum_add_distrib, ironingCycle_mul,
      Finset.sum_sub_distrib]
    rw [sum_ite_succ_eq (fun s => ironingGap P s.castSucc) k,
      sum_ite_pred_eq (fun _ => ironingGap P k.castSucc) k]
    have hsucc : (if h : k.val + 1 < n + 1 then
        ironingGap P (⟨k.val + 1, h⟩ : Fin (n + 1)).castSucc else 0) = ironingGap P k.succ := by
      split_ifs with h
      · congr 1
      · have hk' : k = Fin.last n := Fin.ext (by simp; omega)
        subst hk'
        simp [ironingGap_last]
    have hpred : (if h : 0 < k.val then ironingGap P k.castSucc else 0) =
        ironingGap P k.castSucc := by
      split_ifs with h
      · rfl
      · have hk' : k = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        subst hk'
        simp [ironingGap_zero]
    rw [hsucc, hpred]
    simp only [FiniteValuePrior.ironedSlope, htail, ironingGap]
    linear_combination hk + hr

end SingleItem

end MathlibExt.GameTheory.MechanismDesign.FlowVirtualWelfare
