/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PricedWardrop
public import MathlibExt.GameTheory.WardropExistence
public import MathlibExt.Analysis.Convex.KarushKuhnTucker
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Existence of priced Wardrop equilibria and efficiency of Pigovian and monopoly prices

On finitely many parallel links with latencies continuous and nondecreasing on `[0, ∞)`, users
with reservation utility `R` and a demand `d ≥ 0`, this file proves that priced Wardrop
equilibria (`IsPricedWardrop`) exist for all nonnegative prices, as the minimizers of a
Beckmann-type potential (`pricedPotential`) over the feasible flows (`pricedFeasible`); that if
every latency is also differentiable at every nonnegative flow, marginal-cost (Pigovian) prices at a
social optimum support that optimum as an equilibrium; and that the equilibrium flow at a
monopolist's profit-maximizing prices maximizes the social surplus.

## Main results

* `exists_isPricedWardrop_and_efficiency`: the three claims together.

## Implementation notes

`IsPricedWardrop` is a Wardrop equilibrium of an augmented routing instance with an outside
option of constant cost `R`. Its Beckmann potential is `pricedPotential + R d` on the feasible
flows, so the characterization of Wardrop equilibria as the minimizers of the Beckmann potential
gives the first claim, and the existence of Wardrop equilibria the equilibrium. The Pigovian claim
applies the Karush–Kuhn–Tucker theorem to the social problem, whose active constraints have
linearly independent derivatives when `d > 0` (the case `d = 0` is direct); the multipliers turn
into the link inequalities of `isPricedWardrop_iff`. For the monopoly claim, equilibrium profit is
at most social surplus. From any feasible flow, first discard the flow on links whose latency
exceeds the reservation utility. On each remaining used link charge the reservation utility minus
its latency; on each unused link charge the nonnegative part of the reservation utility minus its
zero-flow latency. The resulting equilibrium earns at least the original flow's social surplus. Thus
a monopoly equilibrium earns its whole social surplus.

## References

* D. Acemoglu and A. Ozdaglar, *Competition and efficiency in congested markets*, Mathematics of
  Operations Research 32(1) (2007), 1–31, Sections 2 and 3.
  https://doi.org/10.1287/moor.1060.0231
-/

@[expose] public section

namespace MathlibExt.GameTheory.SelfishRouting

open Finset

variable {ι : Type*} [Fintype ι]

-- The link flows that are nonnegative and use at most the demand `d`.
def pricedFeasible (d : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ d}

-- The Beckmann-type potential `∑ i, ∫₀^{x i} (ℓ i + p i) - R ∑ i, x i` of priced routing.
noncomputable def pricedPotential (ℓ : ι → ℝ → ℝ) (p : ι → ℝ) (R : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, (∫ t in (0 : ℝ)..x i, (ℓ i t + p i)) - R * ∑ i, x i

/-! ### Existence, through the Beckmann potential of the augmented instance -/

open scoped Classical in
-- Every feasible augmented flow is the augmented flow of its link flows.
private theorem eq_flowWithOutside {ℓ : ι → ℝ → ℝ} {p : ι → ℝ} {R d : ℝ} {g : Option ι → ℝ}
    (hg : (routingWithOutside ℓ p R).IsFeasible (fun _ => d) g) :
    g = flowWithOutside d (fun i => g (some i)) := by
  funext j
  cases j with
  | none =>
    have h := hg.2 ()
    simp only [routingWithOutside, Finset.filter_true, Fintype.sum_option] at h
    simp only [flowWithOutside, Option.elim]
    linarith
  | some i => rfl

open scoped Classical in
-- On the feasible set, the augmented Beckmann potential is the potential plus `R d`.
private theorem beckmannPotential_withOutside (ℓ : ι → ℝ → ℝ) (p : ι → ℝ) (R d : ℝ)
    {x : ι → ℝ} (hx : x ∈ pricedFeasible d) :
    (routingWithOutside ℓ p R).beckmannPotential (flowWithOutside d x) =
      pricedPotential ℓ p R x + R * d := by
  have hnn : ∀ j, 0 ≤ flowWithOutside d x j := fun j => by
    cases j with
    | none => exact sub_nonneg.2 hx.2
    | some i => exact hx.1 i
  rw [RoutingInstance.beckmannPotential_eq_sum_integral _ hnn, Fintype.sum_option]
  simp only [edgeFlow_withOutside]
  simp only [flowWithOutside, routingWithOutside, Option.elim, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, pricedPotential]
  ring

open scoped Classical in
omit [Fintype ι] in
-- The augmented instance's latencies are continuous on `[0, ∞)`.
private theorem continuousOn_latency_withOutside {ℓ : ι → ℝ → ℝ} (p : ι → ℝ) (R : ℝ)
    (hc : ∀ i, ContinuousOn (ℓ i) (Set.Ici 0)) (e : Option ι) :
    ContinuousOn ((routingWithOutside ℓ p R).latency e) (Set.Ici 0) := by
  cases e with
  | none => exact continuousOn_const
  | some i => exact (hc i).add continuousOn_const

open scoped Classical in
omit [Fintype ι] in
-- The augmented instance's latencies are nondecreasing on `[0, ∞)`.
private theorem monotoneOn_latency_withOutside {ℓ : ι → ℝ → ℝ} (p : ι → ℝ) (R : ℝ)
    (hm : ∀ i, MonotoneOn (ℓ i) (Set.Ici 0)) (e : Option ι) :
    MonotoneOn ((routingWithOutside ℓ p R).latency e) (Set.Ici 0) := by
  cases e with
  | none => exact monotoneOn_const
  | some i =>
    intro a ha b hb hab
    change ℓ i a + p i ≤ ℓ i b + p i
    linarith [hm i ha hb hab]

-- The priced Wardrop equilibria are the minimizers of the potential over the feasible set.
private theorem isPricedWardrop_iff_isMinOn {ℓ : ι → ℝ → ℝ} {p : ι → ℝ} {d R : ℝ}
    (hc : ∀ i, ContinuousOn (ℓ i) (Set.Ici 0)) (hm : ∀ i, MonotoneOn (ℓ i) (Set.Ici 0))
    (hp : ∀ i, 0 ≤ p i) (x : ι → ℝ) :
    IsPricedWardrop ℓ p d R x ↔
      x ∈ pricedFeasible d ∧ IsMinOn (pricedPotential ℓ p R) (pricedFeasible d) x := by
  classical
  have hfeas : ∀ y, (routingWithOutside ℓ p R).IsFeasible (fun _ => d) (flowWithOutside d y) ↔
      y ∈ pricedFeasible d := fun y => feasible_withOutside_iff ℓ p d R y
  have hd : x ∈ pricedFeasible d → 0 ≤ d := fun hx =>
    (Finset.sum_nonneg fun i _ => hx.1 i).trans hx.2
  have key := fun hd : 0 ≤ d =>
    ((routingWithOutside ℓ p R).isWardrop_iff_isMinOn_beckmannPotential_and_edgeFlow_unique
      (fun _ => d) (fun _ => hd) (continuousOn_latency_withOutside p R hc)
      (monotoneOn_latency_withOutside p R hm)).1
  unfold IsPricedWardrop
  constructor
  · rintro ⟨-, -, -, hF, hW⟩
    have hx := (hfeas x).1 hF
    refine ⟨hx, isMinOn_iff.2 fun y hy => ?_⟩
    have := isMinOn_iff.1 (((key (hd hx)) _ hF).1 hW) _ ((hfeas y).2 hy)
    rw [beckmannPotential_withOutside ℓ p R d hx, beckmannPotential_withOutside ℓ p R d hy]
      at this
    linarith
  · rintro ⟨hx, hmin⟩
    have hF := (hfeas x).2 hx
    refine ⟨hc, hm, hp, hF, ((key (hd hx)) _ hF).2 (isMinOn_iff.2 fun g hg => ?_)⟩
    have hg' : g = flowWithOutside d (fun i => g (some i)) := eq_flowWithOutside hg
    have hgK : (fun i => g (some i)) ∈ pricedFeasible d := (hfeas _).1 (hg' ▸ hg)
    rw [hg', beckmannPotential_withOutside ℓ p R d hx,
      beckmannPotential_withOutside ℓ p R d hgK]
    linarith [isMinOn_iff.1 hmin _ hgK]

-- For a nonnegative demand, a priced Wardrop equilibrium exists.
private theorem exists_isPricedWardrop {ℓ : ι → ℝ → ℝ} {p : ι → ℝ} {d R : ℝ}
    (hc : ∀ i, ContinuousOn (ℓ i) (Set.Ici 0)) (hm : ∀ i, MonotoneOn (ℓ i) (Set.Ici 0))
    (hp : ∀ i, 0 ≤ p i) (hd : 0 ≤ d) : ∃ x, IsPricedWardrop ℓ p d R x := by
  classical
  obtain ⟨f, hf, hW⟩ := (routingWithOutside ℓ p R).exists_isWardrop
    (continuousOn_latency_withOutside p R hc) (r := fun _ => d) (fun _ => hd)
    (fun _ => ⟨none, rfl⟩)
  refine ⟨fun i => f (some i), ?_⟩
  unfold IsPricedWardrop
  rw [← eq_flowWithOutside hf]
  exact ⟨hc, hm, hp, hf, hW⟩

/-! ### Monopoly prices -/

-- At an equilibrium the provider earns at most the social surplus: used links cost at most `R`.
private theorem pricedProviderProfit_le {ℓ : ι → ℝ → ℝ} {p : ι → ℝ} {d R : ℝ} {x : ι → ℝ}
    (h : IsPricedWardrop ℓ p d R x) :
    pricedProviderProfit p x ≤ pricedSocialSurplus ℓ R x := by
  obtain ⟨-, -, -, hx, -, hused, -⟩ := isPricedWardrop_iff.1 h
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (hx i).eq_or_lt with h0 | hpos
  · rw [← h0]
    simp
  · exact mul_le_mul_of_nonneg_left (by linarith [(hused i hpos).2]) (hx i)

-- Pricing every used link at `R` minus its latency turns the useful part of a feasible flow into
-- an equilibrium whose provider profit is at least the flow's social surplus.
private theorem exists_isPricedWardrop_surplus_le {ℓ : ι → ℝ → ℝ} {d R : ℝ}
    (hc : ∀ i, ContinuousOn (ℓ i) (Set.Ici 0)) (hm : ∀ i, MonotoneOn (ℓ i) (Set.Ici 0))
    {y : ι → ℝ} (hy : y ∈ pricedFeasible d) :
    ∃ p x, IsPricedWardrop ℓ p d R x ∧ pricedSocialSurplus ℓ R y ≤ pricedProviderProfit p x := by
  classical
  set y' : ι → ℝ := fun i => if ℓ i (y i) ≤ R then y i else 0 with hy'
  set p' : ι → ℝ := fun i => if 0 < y' i then R - ℓ i (y' i) else max (R - ℓ i 0) 0 with hp'
  have hy'nn : ∀ i, 0 ≤ y' i := fun i => by
    simp only [hy']
    split_ifs
    · exact hy.1 i
    · exact le_rfl
  have hused : ∀ i, 0 < y' i → y' i = y i ∧ ℓ i (y i) ≤ R := fun i hi => by
    simp only [hy'] at hi ⊢
    split_ifs at hi ⊢ with h
    · exact ⟨rfl, h⟩
    · exact absurd hi (lt_irrefl 0)
  have hp'nn : ∀ i, 0 ≤ p' i := fun i => by
    simp only [hp']
    split_ifs with h
    · obtain ⟨he, hle⟩ := hused i h
      rw [he]
      linarith
    · exact le_max_right _ _
  have hcost : ∀ i, R ≤ ℓ i (y' i) + p' i := fun i => by
    simp only [hp']
    split_ifs with h
    · linarith
    · have : y' i = 0 := le_antisymm (not_lt.1 h) (hy'nn i)
      rw [this]
      linarith [le_max_left (R - ℓ i 0) 0]
  have hcost_used : ∀ i, 0 < y' i → ℓ i (y' i) + p' i = R := fun i h => by
    simp only [hp', ite_eq_left h]
    ring
  have hsum : ∑ i, y' i ≤ d := (Finset.sum_le_sum fun i _ => by
    simp only [hy']
    split_ifs
    · exact le_rfl
    · exact hy.1 i).trans hy.2
  refine ⟨p', y', isPricedWardrop_iff.2 ⟨hc, hm, hp'nn, hy'nn, hsum, fun i hi =>
    ⟨fun j => (hcost_used i hi).symm ▸ hcost j, (hcost_used i hi).le⟩,
    fun ⟨j, hj⟩ => absurd hj (not_lt.2 (hcost j))⟩, ?_⟩
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : 0 < y' i
  · obtain ⟨he, hle⟩ := hused i h
    rw [← he, show p' i = R - ℓ i (y' i) from ite_eq_left h]
  · have h0 : y' i = 0 := le_antisymm (not_lt.1 h) (hy'nn i)
    rw [h0, zero_mul]
    by_cases hl : ℓ i (y i) ≤ R
    · have : y i = 0 := by simpa [hy', hl] using h0
      rw [this, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (hy.1 i) (by linarith [not_le.1 hl])


/-! ### Pigovian prices, through the KKT conditions of the social problem -/

open ContinuousLinearMap in
-- The negative social surplus has, at `x`, the derivative
-- `y ↦ -∑ i (R - ℓ i (x i) - x i ℓ i' (x i)) y i`.
private theorem hasFDerivAt_neg_pricedSocialSurplus {ℓ : ι → ℝ → ℝ} {R : ℝ} {x : ι → ℝ}
    (hd : ∀ i, DifferentiableAt ℝ (ℓ i) (x i)) :
    HasFDerivAt (fun y : ι → ℝ => -pricedSocialSurplus ℓ R y)
      (-∑ i, (R - ℓ i (x i) - x i * deriv (ℓ i) (x i)) • proj (R := ℝ) (φ := fun _ : ι => ℝ) i)
      x := by
  have h : ∀ i ∈ (univ : Finset ι), HasFDerivAt (fun y : ι → ℝ => y i * (R - ℓ i (y i)))
      ((R - ℓ i (x i) - x i * deriv (ℓ i) (x i)) • proj (R := ℝ) (φ := fun _ : ι => ℝ) i) x := by
    intro i _
    have h1 : HasDerivAt (fun t => t * (R - ℓ i t))
        (1 * (R - ℓ i (x i)) + x i * (0 - deriv (ℓ i) (x i))) (x i) :=
      (hasDerivAt_id (x i)).mul ((hasDerivAt_const _ R).sub (hd i).hasDerivAt)
    have h2 := h1.comp_hasFDerivAt x (proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt
    rw [show 1 * (R - ℓ i (x i)) + x i * (0 - deriv (ℓ i) (x i)) =
      R - ℓ i (x i) - x i * deriv (ℓ i) (x i) by ring] at h2
    exact h2
  change HasFDerivAt (fun y : ι → ℝ => -∑ i, y i * (R - ℓ i (y i))) _ x
  exact (HasFDerivAt.fun_sum h).neg

-- The derivative of a function nondecreasing on `[0, ∞)` is nonnegative there.
private theorem deriv_nonneg_of_monotoneOn {f : ℝ → ℝ} (hm : MonotoneOn f (Set.Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) (hd : DifferentiableAt ℝ f t) : 0 ≤ deriv f t := by
  refine hd.hasDerivAt.hasDerivWithinAt.nonneg_of_monotoneOn ?_ hm
  rw [accPt_principal_iff_nhdsWithin]
  exact (nhdsGT_neBot t).mono (nhdsWithin_mono t fun s (hs : t < s) =>
    ⟨ht.trans hs.le, ne_of_gt hs⟩)

omit [Fintype ι] in
open scoped Classical in
-- A family of functionals with a dual family of vectors is linearly independent.
private theorem linearIndependent_of_dual {A : Type*} [Finite A] {v : A → (ι → ℝ) →L[ℝ] ℝ}
    (w : A → ι → ℝ) (h : ∀ a b, v a (w b) = if a = b then 1 else 0) :
    LinearIndependent ℝ v :=
  LinearIndependent.of_pairwise_dual_eq_zero_one v
    (fun b => ⟨⟨fun T => T (w b), fun _ _ => rfl⟩, fun _ _ => rfl⟩)
    (fun a b hab => by simp [h, Ne.symm hab]) (fun a => by simp [h])

-- The constraints of the social problem as `g k y ≤ 0`: the demand (`k = 0`) and the
-- nonnegativity of each link flow (`k = succ (e i)`).
private noncomputable def socialConstraint (e : ι ≃ Fin (Fintype.card ι)) (d : ℝ) :
    Fin (Fintype.card ι + 1) → (ι → ℝ) → ℝ :=
  Fin.cons (fun y => ∑ i, y i - d) fun k y => -y (e.symm k)

private theorem socialConstraint_le_iff (e : ι ≃ Fin (Fintype.card ι)) (d : ℝ) (y : ι → ℝ) :
    (∀ k, socialConstraint e d k y ≤ 0) ↔ y ∈ pricedFeasible d := by
  rw [Fin.forall_fin_succ]
  simp only [socialConstraint, Fin.cons_zero, Fin.cons_succ, sub_nonpos, neg_nonpos]
  constructor
  · rintro ⟨hs, hk⟩
    exact ⟨fun i => by simpa using hk (e i), hs⟩
  · rintro ⟨hy, hs⟩
    exact ⟨hs, fun k => hy _⟩

open ContinuousLinearMap in
private theorem hasFDerivAt_socialConstraint (e : ι ≃ Fin (Fintype.card ι)) (d : ℝ)
    (x : ι → ℝ) (k : Fin (Fintype.card ι + 1)) :
    HasFDerivAt (socialConstraint e d k)
      ((Fin.cons (∑ i, proj (R := ℝ) (φ := fun _ : ι => ℝ) i)
        fun k => -proj (R := ℝ) (φ := fun _ : ι => ℝ) (e.symm k) :
          Fin (Fintype.card ι + 1) → (ι → ℝ) →L[ℝ] ℝ) k) x := by
  refine Fin.cases ?_ (fun k => ?_) k
  · simp only [socialConstraint, Fin.cons_zero]
    exact (HasFDerivAt.fun_sum fun i _ =>
      (proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt).sub_const d
  · simp only [socialConstraint, Fin.cons_succ]
    exact (proj (R := ℝ) (φ := fun _ : ι => ℝ) (e.symm k)).hasFDerivAt.neg

-- KKT for the social problem: at a social optimum there are multipliers `μ ≥ 0` (demand) and
-- `λ i ≥ 0` (nonnegativity) with complementary slackness and
-- `ℓ i (x i) + x i ℓ i' (x i) = R - μ + λ i` for every link.
private theorem exists_multipliers {ℓ : ι → ℝ → ℝ} {d R : ℝ}
    (hdiff : ∀ i t, 0 ≤ t → DifferentiableAt ℝ (ℓ i) t) {x : ι → ℝ}
    (hx : x ∈ pricedFeasible d) (hmax : IsMaxOn (pricedSocialSurplus ℓ R) (pricedFeasible d) x) :
    ∃ μ : ℝ, ∃ lam : ι → ℝ, 0 ≤ μ ∧ (∀ i, 0 ≤ lam i) ∧ μ * (∑ i, x i - d) = 0 ∧
      (∀ i, lam i * x i = 0) ∧ ∀ i, ℓ i (x i) + x i * deriv (ℓ i) (x i) = R - μ + lam i := by
  classical
  have hd0 : 0 ≤ d := (Finset.sum_nonneg fun i _ => hx.1 i).trans hx.2
  rcases hd0.eq_or_lt with hd | hd
  · -- `d = 0`: the only feasible flow is zero.
    subst hd
    have hx0 : ∀ i, x i = 0 := fun i =>
      le_antisymm ((Finset.single_le_sum (fun j _ => hx.1 j) (mem_univ i)).trans hx.2) (hx.1 i)
    refine ⟨∑ i, |R - ℓ i 0|, fun i => ℓ i 0 - R + ∑ j, |R - ℓ j 0|,
      Finset.sum_nonneg fun i _ => abs_nonneg _, fun i => ?_, by simp [hx0], fun i => by
        simp [hx0], fun i => by simp only [hx0, zero_mul, add_zero]; ring⟩
    have := (le_abs_self (R - ℓ i 0)).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (R - ℓ j 0)) (mem_univ i))
    linarith
  -- `d > 0`: the Karush–Kuhn–Tucker theorem applies.
  set e := Fintype.equivFin ι
  set g := socialConstraint e d
  set L : Fin (Fintype.card ι + 1) → (ι → ℝ) →L[ℝ] ℝ :=
    Fin.cons (∑ i, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)
      fun k => -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) (e.symm k) with hL
  have hgd : ∀ k, HasFDerivAt (g k) (L k) x := hasFDerivAt_socialConstraint e d x
  have hfd := hasFDerivAt_neg_pricedSocialSurplus (R := R) fun i => hdiff i _ (hx.1 i)
  have hset : {y | ∀ k, g k y ≤ 0} = pricedFeasible d := by
    ext y
    exact socialConstraint_le_iff e d y
  have hmin :
      IsLocalMinOn (fun y : ι → ℝ => -pricedSocialSurplus ℓ R y) {y | ∀ k, g k y ≤ 0} x := by
    rw [hset]
    refine (isMinOn_iff.2 fun y hy => ?_).isLocalMinOn
    change -pricedSocialSurplus ℓ R x ≤ -pricedSocialSurplus ℓ R y
    linarith [isMaxOn_iff.1 hmax y hy]
  -- The single vectors.
  have hL0 : ∀ j, L 0 (Pi.single j 1) = 1 := fun j => by
    simp [hL, Pi.single_apply]
  have hLs : ∀ k j, L k.succ (Pi.single j 1) = if e.symm k = j then -1 else 0 := fun k j => by
    simp only [hL, Fin.cons_succ, _root_.neg_apply, ContinuousLinearMap.proj_apply,
      Pi.single_apply]
    split_ifs <;> simp
  -- Linear independence of the active constraints' derivatives.
  have hLICQ : LinearIndependent ℝ
      (fun k : {k : Fin (Fintype.card ι + 1) // g k x = 0} => fderiv ℝ (g k.val) x) := by
    simp only [fun k => (hgd k).fderiv]
    by_cases hsum : ∑ i, x i = d
    · obtain ⟨j₀, hj₀⟩ : ∃ j, 0 < x j := by
        by_contra hne
        push Not at hne
        have : ∑ i, x i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hne i) (hx.1 i)
        linarith
      refine linearIndependent_of_dual (fun a => (Fin.cons (Pi.single j₀ 1)
        fun k => Pi.single j₀ 1 - Pi.single (e.symm k) 1 : Fin (Fintype.card ι + 1) → ι → ℝ)
          a.val) fun a b => ?_
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      have hne : ∀ k : Fin (Fintype.card ι), g k.succ x = 0 → e.symm k ≠ j₀ := fun k hk heq => by
        simp only [g, socialConstraint, Fin.cons_succ, neg_eq_zero] at hk
        rw [heq] at hk
        exact hj₀.ne' hk
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => simpa using hL0 j₀
        | succ k =>
          simp only [Fin.cons_succ, map_sub, hL0, sub_self, Subtype.mk.injEq,
            (Fin.succ_ne_zero k).symm, ite_false]
      | succ k =>
        induction b using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, hLs, ite_eq_right (hne k ha), Subtype.mk.injEq,
            Fin.succ_ne_zero, ite_false]
        | succ k' =>
          have hk0 : ¬k = e j₀ := fun h => hne k ha (by rw [h, Equiv.symm_apply_apply])
          simp only [Fin.cons_succ, map_sub, hLs, Subtype.mk.injEq, Fin.succ_inj,
            e.symm_apply_eq, Equiv.apply_symm_apply, hk0, ite_false, zero_sub]
          by_cases hkk : k = k'
          · subst hkk
            simp
          · simp [hkk]
    · refine linearIndependent_of_dual (fun a => (Fin.cons 0
        fun k => -Pi.single (e.symm k) 1 : Fin (Fintype.card ι + 1) → ι → ℝ) a.val)
          fun a b => ?_
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      have h0 : ∀ {c : Fin (Fintype.card ι + 1)}, g c x = 0 → c ≠ 0 := fun hc h => by
        subst h
        simp only [g, socialConstraint, Fin.cons_zero, sub_eq_zero] at hc
        exact hsum hc
      induction a using Fin.cases with
      | zero => exact absurd rfl (h0 ha)
      | succ k =>
        induction b using Fin.cases with
        | zero => exact absurd rfl (h0 hb)
        | succ k' =>
          simp only [Fin.cons_succ, map_neg, hLs, Subtype.mk.injEq, Fin.succ_inj]
          by_cases hkk : k = k'
          · subst hkk
            simp
          · have : e.symm k ≠ e.symm k' := fun h => hkk (e.symm.injective h)
            simp [hkk, this]
  obtain ⟨lam', hlam', hcomp, hstat⟩ :=
    MathlibExt.Analysis.Convex.KarushKuhnTucker.karush_kuhn_tucker_inequality
      hfd.differentiableAt (fun k => (hgd k).differentiableAt)
      (fun k => (socialConstraint_le_iff e d x).2 hx k) hmin hLICQ
  rw [hfd.fderiv] at hstat
  simp only [fun k => (hgd k).fderiv] at hstat
  refine ⟨lam' 0, fun i => lam' (e i).succ, hlam' 0, fun i => hlam' _, ?_, fun i => ?_, fun j => ?_⟩
  · simpa [g, socialConstraint] using hcomp 0
  · have := hcomp (e i).succ
    simp only [g, socialConstraint, Fin.cons_succ, Equiv.symm_apply_apply, mul_neg,
      neg_eq_zero] at this
    exact this
  · have h := congrArg (fun T : (ι → ℝ) →L[ℝ] ℝ => T (Pi.single j 1)) hstat
    simp only [_root_.add_apply, _root_.neg_apply, _root_.sum_apply, _root_.smul_apply,
      smul_eq_mul, ContinuousLinearMap.proj_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.sum_univ_succ, hL0, hLs,
      _root_.zero_apply] at h
    have hs : ∑ k : Fin (Fintype.card ι), (if e.symm k = j then lam' k.succ * -1 else 0) =
        -lam' (e j).succ := by
      simp_rw [e.symm_apply_eq]
      rw [Finset.sum_ite_eq']
      simp
    rw [hs] at h
    linarith


-- With latencies differentiable on `[0, ∞)`, a social optimum is a priced Wardrop equilibrium at
-- the marginal-cost prices `x i * ℓ i' (x i)`.
private theorem isPricedWardrop_marginalCost {ℓ : ι → ℝ → ℝ} {d R : ℝ}
    (hc : ∀ i, ContinuousOn (ℓ i) (Set.Ici 0)) (hm : ∀ i, MonotoneOn (ℓ i) (Set.Ici 0))
    (hdiff : ∀ i t, 0 ≤ t → DifferentiableAt ℝ (ℓ i) t) {x : ι → ℝ} (hx : x ∈ pricedFeasible d)
    (hmax : IsMaxOn (pricedSocialSurplus ℓ R) (pricedFeasible d) x) :
    IsPricedWardrop ℓ (fun i => x i * deriv (ℓ i) (x i)) d R x := by
  obtain ⟨μ, lam, hμ, hlam, hμc, hlamc, hstat⟩ := exists_multipliers hdiff hx hmax
  have hlam0 : ∀ i, 0 < x i → lam i = 0 := fun i hi =>
    (mul_eq_zero.1 (hlamc i)).resolve_right hi.ne'
  refine isPricedWardrop_iff.2 ⟨hc, hm, fun i => mul_nonneg (hx.1 i)
    (deriv_nonneg_of_monotoneOn (hm i) (hx.1 i) (hdiff i _ (hx.1 i))), hx.1, hx.2,
    fun i hi => ⟨fun j => ?_, ?_⟩, fun ⟨j, hj⟩ => ?_⟩
  · rw [hstat i, hstat j, hlam0 i hi]
    linarith [hlam j]
  · rw [hstat i, hlam0 i hi]
    linarith
  · rw [hstat j] at hj
    have hμpos : 0 < μ := by linarith [hlam j]
    linarith [(mul_eq_zero.1 hμc).resolve_left hμpos.ne']

/-! ### The theorem -/

/-- **Existence of priced Wardrop equilibria and efficiency of Pigovian and monopoly prices.**
Consider finitely many parallel links whose latencies `ℓ i` are continuous and nondecreasing on
`[0, ∞)`, users with reservation utility `R`, and a demand `d ≥ 0`; a flow is feasible when it is
nonnegative and its total is at most `d`.

* For every price vector `p ≥ 0`, the priced Wardrop equilibria are exactly the feasible minimizers
  of the potential `∑ i ∫_0^{x i} (ℓ i + p i) - R ∑ i x i` over the feasible flows, and one exists.
* If every `ℓ i` is differentiable at every point of `[0, ∞)`, then at every social optimum `x`, a
  feasible flow maximizing the social surplus `∑ i x i (R - ℓ i (x i))`, the marginal-cost
  (Pigovian) prices `p i = x i ℓ i'(x i)` make `x` a priced Wardrop equilibrium.
* If a single monopolist owning all the links sets prices `p` with an equilibrium response `x`, and
  no prices with any equilibrium response give a higher profit `∑ i p i x i`, then `x` is a
  feasible flow maximizing the social surplus, and the monopolist's profit plus the consumer
  surplus equals that maximal social surplus; moreover the consumer surplus is zero, the
  monopolist charging `R - ℓ i (x i)` on every link `i` with `x i > 0`.

Source's version: the source assumes latencies that are moreover convex, zero at zero flow and
possibly infinite beyond a capacity. It states the monopoly result as the equality of the flows of
monopoly equilibria and the social optima, with the prices `R - ℓ i (x i)` on used links. The
Pigovian claim needs neither convexity nor more than differentiability on `[0, ∞)`, and the
monopoly claim neither.

Source: D. Acemoglu and A. Ozdaglar, "Competition and efficiency in congested markets",
Mathematics of Operations Research 32(1) (2007), 1–31 (read in the copy of the published article
posted on Acemoglu's MIT website), Section 2, Lemma 2.1, Proposition 2.1 with problem (4),
Definition 2.2 with equations (7) and (8), and Section 3, Definition 3.1 and Proposition 3.2;
derived here: the Pigovian claim, by comparing the optimality conditions (7) of the social problem
with the equilibrium conditions (2), and the proof of the part of Proposition 3.2 stated here, that
the flow of a monopoly equilibrium is a social optimum with the prices `R - ℓ i (x i)` on used
links, which the source omits. -/
theorem exists_isPricedWardrop_and_efficiency (ℓ : ι → ℝ → ℝ) (d R : ℝ) (hd : 0 ≤ d)
    (hc : ∀ i, ContinuousOn (ℓ i) (Set.Ici 0)) (hm : ∀ i, MonotoneOn (ℓ i) (Set.Ici 0)) :
    (∀ p : ι → ℝ, (∀ i, 0 ≤ p i) →
      (∀ x, IsPricedWardrop ℓ p d R x ↔
        x ∈ pricedFeasible d ∧ IsMinOn (pricedPotential ℓ p R) (pricedFeasible d) x) ∧
      ∃ x, IsPricedWardrop ℓ p d R x) ∧
    ((∀ i t, 0 ≤ t → DifferentiableAt ℝ (ℓ i) t) → ∀ x ∈ pricedFeasible d,
      IsMaxOn (pricedSocialSurplus ℓ R) (pricedFeasible d) x →
        IsPricedWardrop ℓ (fun i => x i * deriv (ℓ i) (x i)) d R x) ∧
    (∀ pM xM, IsPricedWardrop ℓ pM d R xM →
      (∀ p x, IsPricedWardrop ℓ p d R x → pricedProviderProfit p x ≤ pricedProviderProfit pM xM) →
        xM ∈ pricedFeasible d ∧ IsMaxOn (pricedSocialSurplus ℓ R) (pricedFeasible d) xM ∧
          pricedProviderProfit pM xM + pricedConsumerSurplus ℓ pM R xM =
            pricedSocialSurplus ℓ R xM ∧
          pricedConsumerSurplus ℓ pM R xM = 0 ∧ ∀ i, 0 < xM i → pM i = R - ℓ i (xM i)) := by
  refine ⟨fun p hp => ⟨isPricedWardrop_iff_isMinOn hc hm hp, exists_isPricedWardrop hc hm hp hd⟩,
    fun hdiff x hx hmax => isPricedWardrop_marginalCost hc hm hdiff hx hmax,
    fun pM xM hM hbest => ?_⟩
  obtain ⟨-, -, -, hxM, hsM, hused, -⟩ := isPricedWardrop_iff.1 hM
  have hmax : IsMaxOn (pricedSocialSurplus ℓ R) (pricedFeasible d) xM := by
    refine isMaxOn_iff.2 fun y hy => ?_
    obtain ⟨p, x, hW, hle⟩ := exists_isPricedWardrop_surplus_le (R := R) hc hm hy
    exact hle.trans ((hbest p x hW).trans (pricedProviderProfit_le hM))
  -- The monopolist earns exactly the social surplus of its equilibrium flow.
  have hcs : pricedConsumerSurplus ℓ pM R xM = 0 := by
    obtain ⟨p, x, hW, hle⟩ := exists_isPricedWardrop_surplus_le (R := R) hc hm ⟨hxM, hsM⟩
    have := pricedProviderProfit_le hM
    have := hbest p x hW
    rw [pricedConsumerSurplus]
    linarith
  have hterm : ∀ i ∈ (univ : Finset ι), 0 ≤ xM i * (R - (ℓ i (xM i) + pM i)) := by
    intro i _
    rcases (hxM i).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · exact mul_nonneg (hxM i) (sub_nonneg.2 (hused i hpos).2)
  refine ⟨⟨hxM, hsM⟩, hmax, by rw [pricedConsumerSurplus]; ring, hcs, fun i hi => ?_⟩
  rw [pricedConsumerSurplus_eq_sum] at hcs
  have h0 := (sum_eq_zero_iff_of_nonneg hterm).1 hcs i (mem_univ i)
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h hi.ne'
  · linarith

end MathlibExt.GameTheory.SelfishRouting
