/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteRevenueProgram
public import MathlibExt.GameTheory.MechanismDesign.RevelationPrinciple
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import MathlibExt.GameTheory.MechanismDesign.VCGTypeDomain
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Full surplus extraction with correlated types

A seller offers one object to finitely many bidders `i : ι`. Bidder `i` has a finite set `M i` of
types and values the object at `w i si` in type `si`; the type profile `θ : ∀ j, M j` has a
common prior `p`. A direct auction `f` maps each profile of reports to an outcome `(q, x)`: bidder
`j` gets the allocation `q j` of the object and pays `x j`, so that bidder `i` of type `si` gets
the quasilinear utility `q i * w i si - x i` (`utility`). The conditional belief of bidder `i` of
type `si` is the vector `s ↦ p (si, s) / Pr[si]` indexed by the profiles `s` of the other
bidders' types (`belief`).

## Main results

* `MathlibExt.GameTheory.MechanismDesign.FullSurplusExtraction.cremer_mclean`: assume that the
  prior's marginals are positive.
  1. If for every bidder the conditional beliefs of its types are linearly independent, then for
     all values `w ≥ 0` some dominant-strategy incentive-compatible auction allocates the object
     to a bidder with the highest value whenever that value is positive, gives every type
     interim utility `0`, and so has expected revenue `E[max_i w i (s i)]`.
  2. If the conditional beliefs of some bidder are linearly dependent, then for some values
     `w ≥ 0` no dominant-strategy incentive-compatible auction does so.
  3. For all values `w ≥ 0` some Bayesian incentive-compatible auction does so if and only if no
     type's conditional belief is a convex combination of the conditional beliefs of the
     bidder's other types.

## Implementation notes

* Allocations are given by numbers `q j`, with `q ≥ 0` and `∑ j, q j ≤ 1` (`IsFeasible`), so an
  auction may randomize. "Allocates the object to a bidder with the highest value whenever that
  value is positive" (`AllocatesToHighest`) means that only bidders with the highest value get a
  positive allocation, and that the whole object is allocated when the highest value is
  positive.
* Interim utilities are `MechanismDesign.interimUtility`, the sum of `p θ` times the utility over
  the profiles `θ` with `θ i = si`. With a positive marginal this is `0` exactly when the
  conditional expectation is `0`.
* The beliefs are vectors indexed by `∀ j : {j // j ≠ i}, M j`; `Equiv.piSplitAt` joins a type of
  bidder `i` and a profile of the others into a profile. A belief divides by
  `FiniteRevenueProgram.sliceMass`, the total weight of the profiles in which bidder `i` has the
  given type, and `sliceMass_eq_sum` writes that weight as a sum over the others' profiles.
* `utility w` is `Taxation.quasilinearUtility` for the valuation `q ↦ q i * w i si`. `IsFeasible f`
  says that `(f θ).1` lies in `SingleItemOptimalAuction.feasibleSet ι` at every profile `θ`; this
  module does not import that measure-theoretic file, and states the two conditions directly.
* Mishra's slides, the source read, take the types to be the values: bidder `i` has a value
  `vᵢ` in a finite set `Vᵢ`, the prior `π` is a probability on `V = V₁ × ⋯ × Vₙ`, a mechanism is
  a pair `(Q, P)` of allocations `Qᵢ : V → [0, 1]` with `∑_j Qⱼ(v) ≤ 1` and payments
  `Pᵢ : V → ℝ`, bidder `i` gets `vᵢ Qᵢ(v) - Pᵢ(v)`, the conditional probability is
  `π(v₋ᵢ | vᵢ) = π(vᵢ, v₋ᵢ) / ∑_{v'₋ᵢ} π(vᵢ, v'₋ᵢ)`, and full surplus extraction means
  `∑_v π(v) ∑_i Pᵢ(v) = ∑_v π(v) max_i vᵢ`. Here a type `si` of bidder `i` carries a value
  `w i si`, so two types may have the same value, and `p` may be any weights.
* Dominant strategies: the Vickrey auction, built as the VCG mechanism with Clarke pivot payments
  (`VCG.isDominantStrategyIncentiveCompatible_groves`), is dominant-strategy incentive compatible
  and allocates efficiently. Linear independence of the beliefs makes the matrix
  `(p (si, s))_{si, s}` surjective as a map on the others' profiles, so there is a fee
  `r i s` with `∑_s p (si, s) r i s` equal to the Vickrey interim utility of every type `si`.
  Charging `r i` on top keeps dominant-strategy incentives, since it does not depend on bidder
  `i`'s report, and makes every interim utility `0`. Conversely, if `∑_si α si • belief si = 0`
  with `α ≠ 0`, the values that make bidder `i` the only bidder with a positive value force
  bidder `i` to win at every profile, hence a payment that does not depend on its report, and
  binding interim utilities then give `∑_si α si w i si = 0`, which fails for suitable values.
* Bayesian incentives: if the belief of `r` is not in the convex hull of the other beliefs, a
  separating hyperplane gives a lottery `z r` on the others' profiles with expectation `0` under
  the belief of `r` and positive expectation under every other belief. Charging the report `r`
  the conditional expected value of its efficient allocation plus a large multiple of `z r`
  makes every interim utility `0` and every misreport unprofitable. Conversely, if the belief of
  `s` is a convex combination of the others, give bidder `i` the value `1` in type `s`, the value
  `2` in its other types, and every other bidder the value `0`: then bidder `i` always wins, the
  payment of the report `s` has conditional expectation `1` under the belief of `s` and at least
  `2` under every other belief, and the convex combination gives `1 ≥ 2`.

## References

* D. Mishra, *Correlation and full surplus extraction*, lecture slides, Indian Statistical
  Institute (2020), the source read: slides "The model", "DSIC mechanisms", "Full surplus
  extraction", "Efficiency is required" and "CM Full surplus extraction theorem" with its proof,
  by a Groves mechanism with participation fees. The slides attribute that theorem to
  J. Crémer and R. P. McLean, *Full extraction of the surplus in Bayesian and dominant strategy
  auctions*, Econometrica 56(6) (1988) 1247–1257.
-/

@[expose] public section

open Finset Matrix

namespace MathlibExt.GameTheory.MechanismDesign.FullSurplusExtraction

open FiniteRevenueProgram (sliceMass)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → Type*} [∀ i, Fintype (M i)]
  [∀ i, DecidableEq (M i)]

/-- **Conditional belief about the other bidders' types.** For weights $p$ on the type profiles,
the conditional belief of type $s_i$ of bidder $i$ is the vector $s \mapsto p(s_i, s) / \Pr[s_i]$
indexed by the profiles $s$ of the other bidders' types, where $p(s_i, s)$ is the weight of the
profile in which bidder $i$ has type $s_i$ and the others have the types $s$, and $\Pr[s_i]$ is
the total weight of the profiles in which bidder $i$ has type $s_i$
(`FiniteRevenueProgram.sliceMass`); the belief is the zero vector when $\Pr[s_i] = 0$.

Source: introduced here, for the conditional probability $\pi(v_{-i} \mid v_i)$ of the other
buyers' values $v_{-i}$ given the value $v_i$ of buyer $i$ in D. Mishra, *Correlation and full
surplus extraction*, lecture slides, Indian Statistical Institute (2020), slide "The model", which
is stated there for a probability $\pi$ on the profiles of values $v_j$, each in a finite set
$V_j$. -/
noncomputable def belief (p : (∀ j, M j) → ℝ) (i : ι) (si : M i) :
    (∀ j : {j // j ≠ i}, M j) → ℝ :=
  fun s => p ((Equiv.piSplitAt i M).symm (si, s)) / sliceMass p i si

/-- **Utility in a single-object auction.** The outcome $o = (q, x)$ gives bidder $j$ the
allocation $q_j$ of the object and charges it $x_j$; bidder $i$ of type $s_i$, with value
$w_i(s_i)$, gets the quasilinear utility $q_i w_i(s_i) - x_i$ of the valuation
$q \mapsto q_i w_i(s_i)$.

Source: introduced here, for the payoff $v_i Q_i(v) - P_i(v)$ of D. Mishra, *Correlation and full
surplus extraction*, lecture slides, Indian Statistical Institute (2020), slide "DSIC mechanisms",
which is stated there for a buyer whose type is its value $v_i$, with an allocation
$Q_i(v) \in [0, 1]$ and a payment $P_i(v)$ at the profile $v$ of values. -/
def utility (w : ∀ i, M i → ℝ) : ∀ i, M i → (ι → ℝ) × (ι → ℝ) → ℝ :=
  Taxation.quasilinearUtility fun i si (q : ι → ℝ) => q i * w i si

/-- **Feasible single-object auction.** At every profile $\theta$ of reports, the auction $f$
gives the outcome $f(\theta) = (q, x)$ and allocates a nonnegative amount $q_j \ge 0$ of the
object to every bidder $j$, with $\sum_j q_j \le 1$.

Source: introduced here, for the allocation rules of D. Mishra, *Correlation and full surplus
extraction*, lecture slides, Indian Statistical Institute (2020), slide "DSIC mechanisms", which
are stated there as maps $Q_i : V \to [0, 1]$, one for each buyer $i$, on the set $V$ of
profiles $v$ of values, with $\sum_j Q_j(v) \le 1$. -/
def IsFeasible (f : (∀ j, M j) → (ι → ℝ) × (ι → ℝ)) : Prop :=
  ∀ θ, (∀ i, 0 ≤ (f θ).1 i) ∧ ∑ i, (f θ).1 i ≤ 1

/-- **Allocation to a highest value.** At every profile $\theta$ of reports, with values
$w_i(\theta_i)$ and outcome $f(\theta) = (q, x)$, the auction $f$ gives a positive allocation
$q_i > 0$ only to bidders $i$ with the highest value, $w_j(\theta_j) \le w_i(\theta_i)$ for every
bidder $j$, and allocates the whole object, $\sum_j q_j = 1$, whenever some value $w_i(\theta_i)$
is positive.

Source: introduced here, for the allocation of the object to the highest valued buyer at every
type profile in D. Mishra, *Correlation and full surplus extraction*, lecture slides, Indian
Statistical Institute (2020), slide "Efficiency is required", which is stated there for buyers
whose types are their values. -/
def AllocatesToHighest (w : ∀ i, M i → ℝ) (f : (∀ j, M j) → (ι → ℝ) × (ι → ℝ)) : Prop :=
  ∀ θ, (∀ i, 0 < (f θ).1 i → ∀ j, w j (θ j) ≤ w i (θ i)) ∧
    ((∃ i, 0 < w i (θ i)) → ∑ i, (f θ).1 i = 1)

/-- **Revenue of a single-object auction.** For weights $p$ on the type profiles, the revenue of
the auction $f$ is $\sum_\theta p(\theta) \sum_j x_j(\theta)$, where $x_j(\theta)$ is the payment
of bidder $j$ in the outcome $f(\theta)$.

Source: introduced here, for the expected payment $\sum_v \pi(v) \sum_i P_i(v)$ of D. Mishra,
*Correlation and full surplus extraction*, lecture slides, Indian Statistical Institute (2020),
slide "Full surplus extraction", which is stated there for a probability $\pi$ on the profiles $v$
of values and the payments $P_i(v)$ of the buyers $i$. -/
def revenue (p : (∀ j, M j) → ℝ) (f : (∀ j, M j) → (ι → ℝ) × (ι → ℝ)) : ℝ :=
  ∑ θ, p θ * ∑ i, (f θ).2 i

/-- **Full surplus of a single-object auction.** For weights $p$ on the type profiles $\theta$
and values $w_j(\theta_j)$, the full surplus is $\sum_\theta p(\theta) \max_j w_j(\theta_j)$, with
the maximum over no bidder read as $0$.

Source: introduced here, for the expected highest value $\sum_v \pi(v) \max_i v_i$ of D. Mishra,
*Correlation and full surplus extraction*, lecture slides, Indian Statistical Institute (2020),
slide "Full surplus extraction", which is stated there for a probability $\pi$ on the profiles
$v$ of the buyers' values $v_i$. -/
noncomputable def fullSurplus (p : (∀ j, M j) → ℝ) (w : ∀ i, M i → ℝ) : ℝ :=
  ∑ θ, p θ * ⨆ i, w i (θ i)

/-! ### Profiles, interim sums and the revenue identity -/

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] in
private theorem utility_apply (w : ∀ i, M i → ℝ) (i : ι) (si : M i) (o : (ι → ℝ) × (ι → ℝ)) :
    utility w i si o = o.1 i * w i si - o.2 i :=
  rfl

omit [Fintype ι] [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] in
private theorem symm_apply_self (i : ι) (a : M i) (s : ∀ j : {j // j ≠ i}, M j) :
    (Equiv.piSplitAt i M).symm (a, s) i = a := by
  simp [Equiv.piSplitAt_symm_apply]

omit [Fintype ι] [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] in
private theorem others_update (θ : ∀ j, M j) (i : ι) (a : M i) :
    (Equiv.piSplitAt i M (Function.update θ i a)).2 = (Equiv.piSplitAt i M θ).2 := by
  funext j
  simp [Equiv.piSplitAt_apply, Function.update_of_ne j.2]

omit [Fintype ι] [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] in
private theorem update_symm (i : ι) (a b : M i) (s : ∀ j : {j // j ≠ i}, M j) :
    Function.update ((Equiv.piSplitAt i M).symm (a, s)) i b =
      (Equiv.piSplitAt i M).symm (b, s) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [Equiv.piSplitAt_symm_apply]
  · simp [Equiv.piSplitAt_symm_apply, h]

/-- The sum over the profiles in which bidder `i` has type `a` is the sum over the others'
profiles. -/
private theorem sum_filter_eq (i : ι) (a : M i) (F : (∀ j, M j) → ℝ) :
    ∑ θ ∈ univ.filter (fun θ : ∀ j, M j => θ i = a), F θ =
      ∑ s : (∀ j : {j // j ≠ i}, M j), F ((Equiv.piSplitAt i M).symm (a, s)) := by
  rw [Finset.sum_filter, ← (Equiv.piSplitAt i M).symm.sum_comp, Fintype.sum_prod_type]
  simp only [symm_apply_self]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun s _ => ite_eq_right_iff.mpr fun h => (hb h).elim
  · simp

theorem sliceMass_eq_sum (p : (∀ j, M j) → ℝ) (i : ι) (si : M i) :
    sliceMass p i si = ∑ s : (∀ j : {j // j ≠ i}, M j), p ((Equiv.piSplitAt i M).symm (si, s)) :=
  sum_filter_eq i si p

private theorem interimUtility_eq (p : (∀ j, M j) → ℝ) (w : ∀ i, M i → ℝ)
    (f : (∀ j, M j) → (ι → ℝ) × (ι → ℝ)) (i : ι) (a : M i) :
    interimUtility p (fun i θ => utility w i (θ i)) i a f =
      ∑ s : (∀ j : {j // j ≠ i}, M j), p ((Equiv.piSplitAt i M).symm (a, s)) *
        utility w i a (f ((Equiv.piSplitAt i M).symm (a, s))) := by
  unfold interimUtility
  rw [sum_filter_eq]
  simp only [symm_apply_self]

private theorem interimUtility_update_eq (p : (∀ j, M j) → ℝ) (w : ∀ i, M i → ℝ)
    (f : (∀ j, M j) → (ι → ℝ) × (ι → ℝ)) (i : ι) (a b : M i) :
    interimUtility p (fun i θ => utility w i (θ i)) i a (fun θ => f (Function.update θ i b)) =
      ∑ s : (∀ j : {j // j ≠ i}, M j), p ((Equiv.piSplitAt i M).symm (a, s)) *
        utility w i a (f ((Equiv.piSplitAt i M).symm (b, s))) := by
  unfold interimUtility
  rw [sum_filter_eq]
  simp only [symm_apply_self, update_symm]

omit [DecidableEq ι] [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] in
/-- With nonnegative values, an auction that is feasible and allocates to a highest value has
`∑_i q i w i = max_i w i` at every profile. -/
private theorem sum_mul_eq_iSup {w : ∀ i, M i → ℝ} (hw : ∀ i si, 0 ≤ w i si)
    {f : (∀ j, M j) → (ι → ℝ) × (ι → ℝ)} (hf : IsFeasible f) (hfa : AllocatesToHighest w f)
    (θ : ∀ j, M j) : ∑ i, (f θ).1 i * w i (θ i) = ⨆ i, w i (θ i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hbdd : BddAbove (Set.range fun i => w i (θ i)) := (Set.finite_range _).bddAbove
  set m := ⨆ i, w i (θ i) with hm
  have hle : ∀ i, w i (θ i) ≤ m := fun i => le_ciSup hbdd i
  have hterm : ∀ i, (f θ).1 i * w i (θ i) = (f θ).1 i * m := by
    intro i
    rcases ((hf θ).1 i).lt_or_eq with hpos | hzero
    · have hmax := (hfa θ).1 i hpos
      rw [le_antisymm (hle i) (ciSup_le hmax)]
    · rw [← hzero, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul]
  have i₀ : ι := Classical.arbitrary ι
  rcases (le_trans (hw i₀ (θ i₀)) (hle i₀)).lt_or_eq with hmpos | hmzero
  · have hex : ∃ i, 0 < w i (θ i) := by
      by_contra hcon
      push Not at hcon
      have : m ≤ 0 := ciSup_le hcon
      linarith
    rw [(hfa θ).2 hex, one_mul]
  · rw [← hmzero, mul_zero]

/-- **Efficient auctions with binding interim utilities extract the full surplus.** Let the
values `w` be nonnegative and the auction `f` feasible. If `f` allocates the object to a bidder
with the highest value whenever that value is positive and every type `si` of every bidder `i`
has interim utility `0`, then the revenue `∑_θ p θ ∑_j (f θ).2 j` is the full surplus
`∑_θ p θ max_j w j (θ j)`.

Source: derived here. -/
theorem revenue_eq_fullSurplus {p : (∀ j, M j) → ℝ} {w : ∀ i, M i → ℝ}
    (hw : ∀ i si, 0 ≤ w i si) {f : (∀ j, M j) → (ι → ℝ) × (ι → ℝ)} (hf : IsFeasible f)
    (hfa : AllocatesToHighest w f)
    (hbind : ∀ i si, interimUtility p (fun i θ => utility w i (θ i)) i si f = 0) :
    revenue p f = fullSurplus p w := by
  have hsplit : ∀ θ, ∑ i, (f θ).2 i =
      (⨆ i, w i (θ i)) - ∑ i, utility w i (θ i) (f θ) := by
    intro θ
    rw [← sum_mul_eq_iSup hw hf hfa θ]
    simp only [utility_apply, Finset.sum_sub_distrib]
    ring
  have hfib : ∀ i, ∑ θ, p θ * utility w i (θ i) (f θ) = 0 := by
    intro i
    rw [← Finset.sum_fiberwise (s := univ) (g := fun θ : ∀ j, M j => θ i)]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h := hbind i a
    unfold interimUtility at h
    exact h
  have hsum : ∑ θ, p θ * ∑ i, (f θ).2 i =
      ∑ θ, p θ * (⨆ i, w i (θ i)) - ∑ i, ∑ θ, p θ * utility w i (θ i) (f θ) := by
    have hθ : ∀ θ, p θ * ∑ i, (f θ).2 i =
        p θ * (⨆ i, w i (θ i)) - ∑ i, p θ * utility w i (θ i) (f θ) := by
      intro θ
      rw [hsplit θ, mul_sub, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun θ _ => hθ θ, Finset.sum_sub_distrib, Finset.sum_comm]
  unfold revenue fullSurplus
  rw [hsum]
  simp [hfib]

/-! ### Beliefs -/

private theorem sliceMass_mul_belief {p : (∀ j, M j) → ℝ} {i : ι} {si : M i}
    (h : 0 < sliceMass p i si) (s : ∀ j : {j // j ≠ i}, M j) :
    sliceMass p i si * belief p i si s = p ((Equiv.piSplitAt i M).symm (si, s)) := by
  unfold belief
  field_simp

private theorem sum_belief {p : (∀ j, M j) → ℝ} {i : ι} {si : M i} (h : 0 < sliceMass p i si) :
    ∑ s, belief p i si s = 1 := by
  unfold belief
  rw [← Finset.sum_div, ← sliceMass_eq_sum]
  exact div_self h.ne'

/-- A weighted sum over the profiles in which bidder `i` has type `si` is the marginal times the
expectation under the conditional belief. -/
private theorem sum_mul_eq_sliceMass_mul {p : (∀ j, M j) → ℝ} {i : ι} {si : M i}
    (h : 0 < sliceMass p i si) (g : (∀ j : {j // j ≠ i}, M j) → ℝ) :
    ∑ s, p ((Equiv.piSplitAt i M).symm (si, s)) * g s =
      sliceMass p i si * ∑ s, belief p i si s * g s := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_assoc, sliceMass_mul_belief h]

/-- The values that give bidder `i` the value `v si` in type `si` and every other bidder the
value `0`. -/
private def onlyBidder (i : ι) (v : M i → ℝ) : ∀ j, M j → ℝ :=
  Function.update (fun j (_ : M j) => (0 : ℝ)) i v

omit [Fintype ι] [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] in
private theorem onlyBidder_self (i : ι) (v : M i → ℝ) : onlyBidder i v i = v := by
  simp [onlyBidder]

omit [Fintype ι] [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] in
private theorem onlyBidder_ne {i j : ι} (h : j ≠ i) (v : M i → ℝ) (sj : M j) :
    onlyBidder i v j sj = 0 := by
  simp [onlyBidder, Function.update_of_ne h]

omit [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] in
/-- If bidder `i` is the only bidder with a positive value, a feasible auction that allocates to a
highest value gives it the whole object. -/
private theorem alloc_eq_one {i : ι} {v : M i → ℝ} (hv : ∀ si, 0 < v si)
    {f : (∀ j, M j) → (ι → ℝ) × (ι → ℝ)} (hf : IsFeasible f)
    (hfa : AllocatesToHighest (onlyBidder i v) f) (θ : ∀ j, M j) : (f θ).1 i = 1 := by
  have hzero : ∀ j, j ≠ i → (f θ).1 j = 0 := by
    intro j hj
    rcases ((hf θ).1 j).lt_or_eq with hpos | h0
    · have h := (hfa θ).1 j hpos i
      rw [onlyBidder_self, onlyBidder_ne hj] at h
      linarith [hv (θ i)]
    · exact h0.symm
  have hsum := (hfa θ).2 ⟨i, by rw [onlyBidder_self]; exact hv (θ i)⟩
  rwa [Finset.sum_eq_single i (fun j _ hj => hzero j hj) (by simp)] at hsum

/-! ### The Vickrey auction -/

section Vickrey

variable [Nonempty ι]

/-- Single-object valuations on the alternatives "bidder `a` wins". -/
private def winVal (w : ∀ i, M i → ℝ) : ∀ i, M i → ι → ℝ :=
  fun i si a => if a = i then w i si else 0

/-- A winner maximizing the welfare of a valuation profile. -/
private noncomputable def chooseWinner (v : ι → ι → ℝ) : ι :=
  Classical.choose (Finset.exists_max_image univ (VCG.welfare v) univ_nonempty)

omit [DecidableEq ι] in
private theorem chooseWinner_spec (v : ι → ι → ℝ) (a : ι) :
    VCG.welfare v a ≤ VCG.welfare v (chooseWinner v) :=
  (Classical.choose_spec (Finset.exists_max_image univ (VCG.welfare v) univ_nonempty)).2 a
    (mem_univ a)

omit [Nonempty ι] [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] in
private theorem welfare_winVal (w : ∀ i, M i → ℝ) (θ : ∀ j, M j) (a : ι) :
    VCG.welfare (VCG.ofTypes (winVal w) θ) a = w a (θ a) := by
  simp [VCG.welfare, VCG.ofTypes, winVal, Finset.sum_ite_eq]

/-- The Vickrey auction: the VCG mechanism with Clarke pivot payments, with the winner's
allocation `1`. -/
private noncomputable def vickrey (w : ∀ i, M i → ℝ) (θ : ∀ j, M j) : (ι → ℝ) × (ι → ℝ) :=
  (fun j => if j = (VCG.direct chooseWinner (VCG.grovesPayment chooseWinner VCG.clarkePivot)
      (winVal w) θ).1 then 1 else 0,
    (VCG.direct chooseWinner (VCG.grovesPayment chooseWinner VCG.clarkePivot) (winVal w) θ).2)

omit [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] in
private theorem utility_vickrey (w : ∀ i, M i → ℝ) (i : ι) (si : M i) (θ : ∀ j, M j) :
    utility w i si (vickrey w θ) = Taxation.quasilinearUtility (winVal w) i si
      (VCG.direct chooseWinner (VCG.grovesPayment chooseWinner VCG.clarkePivot) (winVal w) θ) := by
  simp only [utility_apply, vickrey, Taxation.quasilinearUtility, winVal]
  set o := VCG.direct chooseWinner (VCG.grovesPayment chooseWinner VCG.clarkePivot) (winVal w) θ
  by_cases h : o.1 = i
  · subst h
    simp
  · have h' : ¬ i = o.1 := fun e => h e.symm
    simp [h, h']

omit [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] in
private theorem isDominantStrategyIncentiveCompatible_vickrey (w : ∀ i, M i → ℝ) :
    IsDominantStrategyIncentiveCompatible (utility w) (vickrey w) := by
  intro i θ si'
  rw [utility_vickrey, utility_vickrey]
  exact VCG.isDominantStrategyIncentiveCompatible_groves chooseWinner_spec
    VCG.clarkePivot_independent (winVal w) i θ si'

omit [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] in
private theorem isFeasible_vickrey (w : ∀ i, M i → ℝ) : IsFeasible (vickrey w) := by
  intro θ
  refine ⟨fun i => ?_, ?_⟩
  · simp only [vickrey]
    split_ifs <;> norm_num
  · simp [vickrey]

omit [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] in
private theorem allocatesToHighest_vickrey (w : ∀ i, M i → ℝ) :
    AllocatesToHighest w (vickrey w) := by
  intro θ
  refine ⟨fun i hi j => ?_, fun _ => by simp [vickrey]⟩
  simp only [vickrey] at hi
  split_ifs at hi with h
  · have hmax := chooseWinner_spec (VCG.ofTypes (winVal w) θ) j
    rw [welfare_winVal, welfare_winVal] at hmax
    rw [h]
    exact hmax
  · norm_num at hi

end Vickrey

/-! ### Dominant strategies -/

/-- Part 1: linear independence of the beliefs gives full extraction in dominant strategies. -/
private theorem exists_dsic {p : (∀ j, M j) → ℝ} (hmarg : ∀ i si, 0 < sliceMass p i si)
    (hli : ∀ i, LinearIndependent ℝ (belief p i)) (w : ∀ i, M i → ℝ) (hw : ∀ i si, 0 ≤ w i si) :
    ∃ f, IsFeasible f ∧ IsDominantStrategyIncentiveCompatible (utility w) f ∧
      AllocatesToHighest w f ∧
      (∀ i si, interimUtility p (fun i θ => utility w i (θ i)) i si f = 0) ∧
      revenue p f = fullSurplus p w := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hf : IsFeasible (fun _ : ∀ j, M j => ((0 : ι → ℝ), (0 : ι → ℝ))) := fun θ => by simp
    have hfa : AllocatesToHighest w (fun _ : ∀ j, M j => ((0 : ι → ℝ), (0 : ι → ℝ))) :=
      fun θ => ⟨fun i => isEmptyElim i, fun ⟨i, _⟩ => isEmptyElim i⟩
    have hbind : ∀ i si, interimUtility p (fun i θ => utility w i (θ i)) i si
        (fun _ : ∀ j, M j => ((0 : ι → ℝ), (0 : ι → ℝ))) = 0 := fun i => isEmptyElim i
    exact ⟨_, hf, fun i => isEmptyElim i, hfa, hbind, revenue_eq_fullSurplus hw hf hfa hbind⟩
  -- The fee of bidder `i` has, under every type, the Vickrey interim utility as expectation.
  have hfee : ∀ i, ∃ r : (∀ j : {j // j ≠ i}, M j) → ℝ, ∀ si,
      ∑ s, p ((Equiv.piSplitAt i M).symm (si, s)) * r s =
        interimUtility p (fun i θ => utility w i (θ i)) i si (vickrey w) := by
    intro i
    let B : Matrix (M i) (∀ j : {j // j ≠ i}, M j) ℝ :=
      Matrix.of fun si s => p ((Equiv.piSplitAt i M).symm (si, s))
    have hrows :
        B.row = (fun si => Units.mk0 (sliceMass p i si) (hmarg i si).ne') • belief p i := by
      funext si s
      simp only [Matrix.row, B, Matrix.of_apply]
      rw [Pi.smul_apply', Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
      exact (sliceMass_mul_belief (hmarg i si) s).symm
    have hB : LinearIndependent ℝ B.row := by
      rw [hrows]
      exact (hli i).units_smul _
    obtain ⟨r, hr⟩ := hB.mulVec_surjective
      (fun si => interimUtility p (fun i θ => utility w i (θ i)) i si (vickrey w))
    refine ⟨r, fun si => ?_⟩
    have h := congrFun hr si
    simpa [Matrix.mulVec, dotProduct, B] using h
  choose r hr using hfee
  let f : (∀ j, M j) → (ι → ℝ) × (ι → ℝ) := fun θ =>
    ((vickrey w θ).1, fun i => (vickrey w θ).2 i + r i (Equiv.piSplitAt i M θ).2)
  have hutil : ∀ i si θ, utility w i si (f θ) =
      utility w i si (vickrey w θ) - r i (Equiv.piSplitAt i M θ).2 := by
    intro i si θ
    simp only [utility_apply, f]
    ring
  have hf : IsFeasible f := isFeasible_vickrey w
  have hfa : AllocatesToHighest w f := allocatesToHighest_vickrey w
  have hbind : ∀ i si, interimUtility p (fun i θ => utility w i (θ i)) i si f = 0 := by
    intro i si
    rw [interimUtility_eq]
    simp only [hutil, Equiv.apply_symm_apply, mul_sub, Finset.sum_sub_distrib, hr]
    rw [interimUtility_eq, sub_self]
  refine ⟨f, hf, fun i θ si' => ?_, hfa, hbind, revenue_eq_fullSurplus hw hf hfa hbind⟩
  rw [hutil, hutil, others_update]
  have := isDominantStrategyIncentiveCompatible_vickrey w i θ si'
  linarith

/-- Part 2: linearly dependent beliefs of one bidder rule out full extraction in dominant
strategies for some values. -/
private theorem not_dsic {p : (∀ j, M j) → ℝ} (hmarg : ∀ i si, 0 < sliceMass p i si) (i : ι)
    (hdep : ¬ LinearIndependent ℝ (belief p i)) :
    ∃ w : ∀ i, M i → ℝ, (∀ i si, 0 ≤ w i si) ∧
      ¬ ∃ f, IsFeasible f ∧ IsDominantStrategyIncentiveCompatible (utility w) f ∧
        AllocatesToHighest w f ∧
        ∀ i si, interimUtility p (fun i θ => utility w i (θ i)) i si f = 0 := by
  obtain ⟨α, hα, si₀, hsi₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  set c : ℝ := 1 + ∑ si, |α si| with hc
  have hcpos : 0 < c := by positivity
  have hαc : ∀ si, |α si| < c := by
    intro si
    have := Finset.single_le_sum (f := fun si => |α si|) (fun si _ => abs_nonneg _)
      (Finset.mem_univ si)
    linarith
  set v : M i → ℝ := fun si => 2 + α si / c with hv
  have hvpos : ∀ si, 0 < v si := by
    intro si
    have h1 : -1 < α si / c := by
      rw [lt_div_iff₀ hcpos]
      have := neg_abs_le (α si)
      linarith [hαc si]
    simp only [hv]
    linarith
  refine ⟨onlyBidder i v, fun j sj => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      rw [onlyBidder_self]
      exact (hvpos sj).le
    · rw [onlyBidder_ne hj]
  rintro ⟨f, hf, hds, hfa, hbind⟩
  have hq := alloc_eq_one hvpos hf hfa
  -- Bidder `i`'s payment does not depend on its report.
  have hpay : ∀ (a b : M i) (s : ∀ j : {j // j ≠ i}, M j),
      (f ((Equiv.piSplitAt i M).symm (a, s))).2 i =
        (f ((Equiv.piSplitAt i M).symm (b, s))).2 i := by
    intro a b s
    have h1 := hds i ((Equiv.piSplitAt i M).symm (a, s)) b
    have h2 := hds i ((Equiv.piSplitAt i M).symm (b, s)) a
    rw [update_symm] at h1 h2
    simp only [utility_apply, hq, one_mul] at h1 h2
    linarith
  -- Binding interim utilities give `v si = E_si[xbar]`.
  set xbar : (∀ j : {j // j ≠ i}, M j) → ℝ := fun s => (f ((Equiv.piSplitAt i M).symm (si₀, s))).2 i
    with hxbar
  have hval : ∀ si, v si = ∑ s, belief p i si s * xbar s := by
    intro si
    have h := hbind i si
    rw [interimUtility_eq] at h
    simp only [utility_apply, hq, one_mul, onlyBidder_self, mul_sub, Finset.sum_sub_distrib] at h
    have h2 : ∑ s, p ((Equiv.piSplitAt i M).symm (si, s)) *
        (f ((Equiv.piSplitAt i M).symm (si, s))).2 i =
        sliceMass p i si * ∑ s, belief p i si s * xbar s := by
      rw [← sum_mul_eq_sliceMass_mul (hmarg i si)]
      exact Finset.sum_congr rfl fun s _ => by rw [hpay si si₀ s]
    have h3 : ∑ s, p ((Equiv.piSplitAt i M).symm (si, s)) * v si = sliceMass p i si * v si := by
      rw [← Finset.sum_mul, sliceMass_eq_sum]
    rw [h2, h3, ← mul_sub] at h
    have := (mul_eq_zero.mp h).resolve_left (hmarg i si).ne'
    linarith
  have hαsum : ∑ si, α si = 0 := by
    have h := congrArg (fun g => ∑ s, g s) hα
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Finset.sum_const_zero] at h
    rw [Finset.sum_comm] at h
    simpa [← Finset.mul_sum, sum_belief (hmarg i _)] using h
  have hzero : ∑ si, α si * v si = 0 := by
    simp only [hval, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    have h := congrFun hα s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    calc ∑ si, α si * (belief p i si s * xbar s) = (∑ si, α si * belief p i si s) * xbar s := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun si _ => by ring
      _ = 0 := by rw [h, zero_mul]
  have hpos : 0 < ∑ si, α si * v si := by
    have hexp : ∑ si, α si * v si = 2 * ∑ si, α si + (∑ si, α si ^ 2) / c := by
      simp only [hv, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun si _ => by ring)
        (Finset.sum_congr rfl fun si _ => by ring)
    rw [hexp, hαsum, mul_zero, zero_add]
    refine div_pos ?_ hcpos
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun si => α si ^ 2)
      (fun si _ => sq_nonneg _) (Finset.mem_univ si₀))
  linarith

/-! ### Bayesian incentives -/

/-- If the belief of type `r` is not a convex combination of the other beliefs, a lottery on the
others' profiles has expectation `0` under the belief of `r` and positive expectation under
every other belief. -/
private theorem exists_lottery {p : (∀ j, M j) → ℝ} (hmarg : ∀ i si, 0 < sliceMass p i si)
    (i : ι) (r : M i) (hr : belief p i r ∉ convexHull ℝ (belief p i '' {s | s ≠ r})) :
    ∃ z : (∀ j : {j // j ≠ i}, M j) → ℝ,
      ∑ s, p ((Equiv.piSplitAt i M).symm (r, s)) * z s = 0 ∧
        ∀ si, si ≠ r → 0 < ∑ s, p ((Equiv.piSplitAt i M).symm (si, s)) * z s := by
  have hclosed : IsClosed (convexHull ℝ (belief p i '' {s | s ≠ r})) :=
    Set.Finite.isClosed_convexHull (𝕜 := ℝ) (Set.toFinite _)
  obtain ⟨g, u, hgx, hgt⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed hr
  set z0 : (∀ j : {j // j ≠ i}, M j) → ℝ := fun k => g (fun j => if k = j then 1 else 0)
    with hz0
  have hg : ∀ b, g b = ∑ k, b k * z0 k := by
    intro b
    have h := LinearMap.pi_apply_eq_sum_univ (g : ((∀ j : {j // j ≠ i}, M j) → ℝ) →ₗ[ℝ] ℝ) b
    simpa [hz0, smul_eq_mul] using h
  refine ⟨fun s => z0 s - g (belief p i r), ?_, fun si hsi => ?_⟩
  · rw [sum_mul_eq_sliceMass_mul (hmarg i r)]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_belief (hmarg i r), one_mul,
      ← hg, sub_self, mul_zero]
  · rw [sum_mul_eq_sliceMass_mul (hmarg i si)]
    refine mul_pos (hmarg i si) ?_
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_belief (hmarg i si), one_mul,
      ← hg]
    have := hgt (belief p i si) (subset_convexHull ℝ _ ⟨si, hsi, rfl⟩)
    linarith

/-- Part 3, sufficiency: convexly independent beliefs give full extraction with Bayesian
incentives. -/
private theorem exists_bic {p : (∀ j, M j) → ℝ} (hp : ∀ θ, 0 ≤ p θ) (hp1 : ∑ θ, p θ = 1)
    (hmarg : ∀ i si, 0 < sliceMass p i si)
    (hconv : ∀ i si, belief p i si ∉ convexHull ℝ (belief p i '' {s | s ≠ si}))
    (w : ∀ i, M i → ℝ) (hw : ∀ i si, 0 ≤ w i si) :
    ∃ f, IsFeasible f ∧ IsBayesIncentiveCompatible p hp hp1 (fun i θ => utility w i (θ i)) f ∧
      AllocatesToHighest w f ∧
      (∀ i si, interimUtility p (fun i θ => utility w i (θ i)) i si f = 0) ∧
      revenue p f = fullSurplus p w := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hf : IsFeasible (fun _ : ∀ j, M j => ((0 : ι → ℝ), (0 : ι → ℝ))) := fun θ => by simp
    have hfa : AllocatesToHighest w (fun _ : ∀ j, M j => ((0 : ι → ℝ), (0 : ι → ℝ))) :=
      fun θ => ⟨fun i => isEmptyElim i, fun ⟨i, _⟩ => isEmptyElim i⟩
    have hbind : ∀ i si, interimUtility p (fun i θ => utility w i (θ i)) i si
        (fun _ : ∀ j, M j => ((0 : ι → ℝ), (0 : ι → ℝ))) = 0 := fun i => isEmptyElim i
    exact ⟨_, hf, fun i => isEmptyElim i, hfa, hbind, revenue_eq_fullSurplus hw hf hfa hbind⟩
  choose z hz0 hzpos using fun i r => exists_lottery hmarg i r (hconv i r)
  let q : (∀ j, M j) → ι → ℝ := fun θ => (vickrey w θ).1
  let V : ∀ i, M i → ℝ := fun i r =>
    ∑ s, p ((Equiv.piSplitAt i M).symm (r, s)) * (q ((Equiv.piSplitAt i M).symm (r, s)) i * w i r)
  let A : ∀ i, M i → ℝ := fun i r => V i r / sliceMass p i r
  let N : ∀ i, M i → M i → ℝ := fun i si r =>
    ∑ s, p ((Equiv.piSplitAt i M).symm (si, s)) *
      (q ((Equiv.piSplitAt i M).symm (r, s)) i * w i si) - sliceMass p i si * A i r
  let D : ∀ i, M i → M i → ℝ := fun i si r =>
    ∑ s, p ((Equiv.piSplitAt i M).symm (si, s)) * z i r s
  let T : ∀ i, M i → M i → ℝ := fun i si r => if si = r then 0 else |N i si r| / D i si r
  let K : ℝ := ∑ i, ∑ si, ∑ r, T i si r
  let f : (∀ j, M j) → (ι → ℝ) × (ι → ℝ) := fun θ =>
    (q θ, fun i => A i (θ i) + K * z i (θ i) (Equiv.piSplitAt i M θ).2)
  have hf : IsFeasible f := isFeasible_vickrey w
  have hfa : AllocatesToHighest w f := allocatesToHighest_vickrey w
  -- Interim utility of type `si` reporting `r`.
  have hrep : ∀ i (si r : M i),
      ∑ s, p ((Equiv.piSplitAt i M).symm (si, s)) *
        utility w i si (f ((Equiv.piSplitAt i M).symm (r, s))) = N i si r - K * D i si r := by
    intro i si r
    simp only [utility_apply, f, symm_apply_self, Equiv.apply_symm_apply, N, D]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have hm : ∑ s, p ((Equiv.piSplitAt i M).symm (si, s)) * A i r = sliceMass p i si * A i r := by
      rw [← Finset.sum_mul, sliceMass_eq_sum]
    rw [hm]
    have hk : ∑ s, p ((Equiv.piSplitAt i M).symm (si, s)) * (K * z i r s) =
        ∑ s, K * (p ((Equiv.piSplitAt i M).symm (si, s)) * z i r s) :=
      Finset.sum_congr rfl fun s _ => by ring
    rw [hk]
    ring
  have hbind : ∀ i r, interimUtility p (fun i θ => utility w i (θ i)) i r f = 0 := by
    intro i r
    rw [interimUtility_eq, hrep]
    have hD : D i r r = 0 := hz0 i r
    have hN : N i r r = 0 := by
      simp only [N, A, V]
      rw [mul_div_cancel₀ _ (hmarg i r).ne', sub_self]
    rw [hD, hN, mul_zero, sub_zero]
  have hbic : IsBayesIncentiveCompatible p hp hp1 (fun i θ => utility w i (θ i)) f := by
    intro i si r
    rw [interimUtility_update_eq, hbind, hrep]
    by_cases hsr : si = r
    · subst hsr
      have := hbind i si
      rw [interimUtility_eq, hrep] at this
      exact this.le
    · have hDpos : 0 < D i si r := hzpos i r si hsr
      have hterm : ∀ i' (si' r' : M i'), 0 ≤ T i' si' r' := by
        intro i' si' r'
        simp only [T]
        split_ifs with h
        · exact le_rfl
        · exact div_nonneg (abs_nonneg _) (hzpos i' r' si' h).le
      have hKge : |N i si r| / D i si r ≤ K := by
        have h1 : T i si r ≤ ∑ r', T i si r' :=
          Finset.single_le_sum (f := T i si) (fun r' _ => hterm i si r') (Finset.mem_univ r)
        have h2 : ∑ r', T i si r' ≤ ∑ si', ∑ r', T i si' r' :=
          Finset.single_le_sum (f := fun si' => ∑ r', T i si' r')
            (fun si' _ => Finset.sum_nonneg fun r' _ => hterm i si' r') (Finset.mem_univ si)
        have h3 : ∑ si', ∑ r', T i si' r' ≤ K :=
          Finset.single_le_sum (f := fun i' => ∑ si', ∑ r', T i' si' r')
            (fun i' _ => Finset.sum_nonneg fun si' _ => Finset.sum_nonneg fun r' _ =>
              hterm i' si' r') (Finset.mem_univ i)
        have hT : T i si r = |N i si r| / D i si r := by simp only [T, hsr, ↓reduceIte]
        linarith
      have hKD : |N i si r| ≤ K * D i si r := by
        rwa [div_le_iff₀ hDpos] at hKge
      linarith [le_abs_self (N i si r)]
  exact ⟨f, hf, hbic, hfa, hbind, revenue_eq_fullSurplus hw hf hfa hbind⟩

/-- Part 3, necessity: a belief that is a convex combination of the other beliefs rules out full
extraction with Bayesian incentives for some values. -/
private theorem not_bic {p : (∀ j, M j) → ℝ} (hp : ∀ θ, 0 ≤ p θ) (hp1 : ∑ θ, p θ = 1)
    (hmarg : ∀ i si, 0 < sliceMass p i si) (i : ι) (s₀ : M i)
    (hin : belief p i s₀ ∈ convexHull ℝ (belief p i '' {s | s ≠ s₀})) :
    ∃ w : ∀ i, M i → ℝ, (∀ i si, 0 ≤ w i si) ∧
      ¬ ∃ f, IsFeasible f ∧ IsBayesIncentiveCompatible p hp hp1 (fun i θ => utility w i (θ i)) f ∧
        AllocatesToHighest w f ∧
        ∀ i si, interimUtility p (fun i θ => utility w i (θ i)) i si f = 0 := by
  set v : M i → ℝ := fun si => if si = s₀ then 1 else 2 with hv
  have hvpos : ∀ si, 0 < v si := by
    intro si
    simp only [hv]
    split_ifs <;> norm_num
  refine ⟨onlyBidder i v, fun j sj => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      rw [onlyBidder_self]
      exact (hvpos sj).le
    · rw [onlyBidder_ne hj]
  rintro ⟨f, hf, hbic, hfa, hbind⟩
  have hq := alloc_eq_one hvpos hf hfa
  set y : (∀ j : {j // j ≠ i}, M j) → ℝ := fun s => (f ((Equiv.piSplitAt i M).symm (s₀, s))).2 i
    with hy
  -- Interim utility of type `si` reporting `s₀`.
  have hrep : ∀ si, ∑ s, p ((Equiv.piSplitAt i M).symm (si, s)) *
      utility (onlyBidder i v) i si (f ((Equiv.piSplitAt i M).symm (s₀, s))) =
        sliceMass p i si * (v si - ∑ s, belief p i si s * y s) := by
    intro si
    simp only [utility_apply, hq, one_mul, onlyBidder_self]
    rw [sum_mul_eq_sliceMass_mul (hmarg i si)]
    congr 1
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_belief (hmarg i si), one_mul]
    rfl
  have hge : ∀ si, si ≠ s₀ → 2 ≤ ∑ s, belief p i si s * y s := by
    intro si hsi
    have h := hbic i si s₀
    rw [interimUtility_update_eq, hbind, hrep] at h
    have hv2 : v si = 2 := by simp [hv, hsi]
    rw [hv2] at h
    have := (mul_nonpos_iff.mp h).elim (fun h' => h'.2)
      fun h' => absurd h'.1 (not_le.mpr (hmarg i si))
    linarith
  have heq : ∑ s, belief p i s₀ s * y s = 1 := by
    have h := hbind i s₀
    rw [interimUtility_eq] at h
    have h' : ∑ s, p ((Equiv.piSplitAt i M).symm (s₀, s)) *
        utility (onlyBidder i v) i s₀ (f ((Equiv.piSplitAt i M).symm (s₀, s))) = 0 := h
    rw [hrep] at h'
    have hv1 : v s₀ = 1 := by simp [hv]
    rw [hv1] at h'
    have := (mul_eq_zero.mp h').resolve_left (hmarg i s₀).ne'
    linarith
  have hlin : IsLinearMap ℝ (fun b : (∀ j : {j // j ≠ i}, M j) → ℝ => ∑ s, b s * y s) :=
    ⟨fun a b => by simp [add_mul, Finset.sum_add_distrib],
      fun c b => by simp [Finset.mul_sum, mul_assoc]⟩
  have hsub : belief p i '' {s | s ≠ s₀} ⊆ {b | 2 ≤ ∑ s, b s * y s} := by
    rintro _ ⟨si, hsi, rfl⟩
    exact hge si hsi
  have hmem := convexHull_min hsub (convex_halfSpace_ge hlin 2) hin
  have : (2 : ℝ) ≤ 1 := by
    have h2 : 2 ≤ ∑ s, belief p i s₀ s * y s := hmem
    linarith
  norm_num at this

/-- **Crémer–McLean full surplus extraction.** Let finitely many bidders `i` have finite type sets
`M i`, let `p ≥ 0` with `∑_θ p θ = 1` be a prior on the type profiles whose marginals
`Pr[si] = ∑_s p (si, s)` are all positive, and let bidder `i` of type `si` have the conditional
belief `s ↦ p (si, s) / Pr[si]` on the profiles `s` of the other bidders' types. In an auction
`f`, the profile of reports `θ` gives bidder `j` the allocation `(f θ).1 j` of the object and
charges it `(f θ).2 j`, and bidder `i` of type `si` with value `w i si` gets
`(f θ).1 i * w i si - (f θ).2 i`. Call `f` a full-extraction auction for the values `w` if it is
feasible (`(f θ).1 ≥ 0` and `∑_j (f θ).1 j ≤ 1`), gives a positive allocation only to bidders
with the highest value and the whole object whenever the highest value is positive, and gives
every type of every bidder interim utility `0`. Then:
1. if for every bidder `i` the conditional beliefs of its types are linearly independent, then
   for all values `w ≥ 0` there is a dominant-strategy incentive-compatible full-extraction
   auction, and its revenue `∑_θ p θ ∑_j (f θ).2 j` is `∑_θ p θ max_j w j (θ j)`;
2. if for some bidder `i` the conditional beliefs of its types are linearly dependent, then for
   some values `w ≥ 0` there is no dominant-strategy incentive-compatible full-extraction
   auction;
3. for all values `w ≥ 0` there is a Bayesian incentive-compatible full-extraction auction
   (truthful reporting is a Bayes–Nash equilibrium), with revenue `∑_θ p θ max_j w j (θ j)`, if
   and only if no type's conditional belief is a convex combination of the conditional beliefs of
   the same bidder's other types.

Source's version: Mishra states clause 1 as the sufficiency of linear independence for a
dominant-strategy auction that is interim individually rational and has expected revenue the
expected highest value, for buyers whose types are their values.

Source: clause 1 as stated in D. Mishra, *Correlation and full surplus extraction*, lecture
slides, Indian Statistical Institute (2020), slide "CM Full surplus extraction theorem", who
attributes it to J. Crémer and R. P. McLean, *Full extraction of the surplus in Bayesian and
dominant strategy auctions*, Econometrica 56(6) (1988) 1247–1257; clauses 2 and 3 are derived
here. -/
theorem cremer_mclean (p : (∀ j, M j) → ℝ) (hp : ∀ θ, 0 ≤ p θ) (hp1 : ∑ θ, p θ = 1)
    (hmarg : ∀ i si, 0 < sliceMass p i si) :
    ((∀ i, LinearIndependent ℝ (belief p i)) →
      ∀ w : ∀ i, M i → ℝ, (∀ i si, 0 ≤ w i si) →
        ∃ f, IsFeasible f ∧ IsDominantStrategyIncentiveCompatible (utility w) f ∧
          AllocatesToHighest w f ∧
          (∀ i si, interimUtility p (fun i θ => utility w i (θ i)) i si f = 0) ∧
          revenue p f = fullSurplus p w) ∧
    (∀ i, ¬ LinearIndependent ℝ (belief p i) →
      ∃ w : ∀ i, M i → ℝ, (∀ i si, 0 ≤ w i si) ∧
        ¬ ∃ f, IsFeasible f ∧ IsDominantStrategyIncentiveCompatible (utility w) f ∧
          AllocatesToHighest w f ∧
          ∀ i si, interimUtility p (fun i θ => utility w i (θ i)) i si f = 0) ∧
    ((∀ i si, belief p i si ∉ convexHull ℝ (belief p i '' {s | s ≠ si})) ↔
      ∀ w : ∀ i, M i → ℝ, (∀ i si, 0 ≤ w i si) →
        ∃ f, IsFeasible f ∧
          IsBayesIncentiveCompatible p hp hp1 (fun i θ => utility w i (θ i)) f ∧
          AllocatesToHighest w f ∧
          (∀ i si, interimUtility p (fun i θ => utility w i (θ i)) i si f = 0) ∧
          revenue p f = fullSurplus p w) := by
  refine ⟨fun hli w hw => exists_dsic hmarg hli w hw, fun i hdep => not_dsic hmarg i hdep,
    ⟨fun hconv w hw => exists_bic hp hp1 hmarg hconv w hw, fun H i si => fun hin => ?_⟩⟩
  obtain ⟨w, hw, hno⟩ := not_bic hp hp1 hmarg i si hin
  obtain ⟨f, hf, hbic, hfa, hbind, -⟩ := H w hw
  exact hno ⟨f, hf, hbic, hfa, hbind⟩

end MathlibExt.GameTheory.MechanismDesign.FullSurplusExtraction
