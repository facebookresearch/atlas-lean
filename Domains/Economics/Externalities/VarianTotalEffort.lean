/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Externalities.VarianSystemReliability
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-!
# Free riding in total-effort system reliability games

In Varian's system reliability game with the total-effort technology, agent `i` exerts effort
`x i ≥ 0` and the system works with probability `P (∑ j, x j)`. Writing `x̄ i` for the agents'
stand-alone optima, this module proves, for a reliability function that is strictly concave and
differentiable on `[0, ∞)`:

* a profile is a pure Nash equilibrium if and only if the aggregate effort is `max_i x̄ i` and
  only agents with the largest benefit-cost ratio `v i / c i` exert effort; when one agent alone
  has the largest ratio, it provides all the effort;
* the equilibrium aggregate effort is at most the socially optimal one, and strictly smaller
  when there are at least two agents and the socially optimal effort is positive;
* the agents exerting effort need not be those with the lowest cost of effort;
* adding agents weakly raises equilibrium reliability under total effort, while under weakest
  link every equilibrium reliability of the larger game is at most that of the original game's
  largest equilibrium.

## Main definitions

* `IsSocialOptimum`: an effort profile minimizing the sum of the agents' expected costs.

## Main results

* `isNash_iff`, `isNash_iff_eq_single`: the equilibria of the total-effort game.
* `sum_le_sum_of_isNash_of_isSocialOptimum`: equilibrium against socially optimal effort.
* `exists_isNash_active_not_cheapest`: the active agent need not have the lowest cost.
* `reliability_le_of_embedding_totalEffort`, `reliability_le_of_embedding_weakestLink`: adding
  agents under total effort and under weakest link.

## Implementation notes

A concave function on `ℝ` that is bounded below is constant, so a nondecreasing reliability with
values in `[0, 1]` cannot be strictly concave on all of `ℝ`; strict concavity and
differentiability are therefore assumed on `[0, ∞)`, where the aggregate effort lies, as Varian
assumes them "at least in the relevant region" (§2). Differentiability on `[0, ∞)` gives the
continuity that makes every agent's stand-alone optimum exist; strict concavity makes it unique,
and makes each agent's best response to the others' total effort `s` the effort that brings the
aggregate to `max s x̄ i`. Differentiability at the largest stand-alone optimum is what ties the
active agents to the largest benefit-cost ratio: with a kink there, agents with different ratios
can share the same stand-alone optimum.

Varian treats two agents and calls the single-provider outcome the case "except in the degenerate
case where each agent has the same benefit/cost ratio" (§3.1); here the number of agents is any,
and the precise form is `isNash_iff_eq_single`. Under weakest link the equilibria form a range of
common effort levels; Varian takes the largest one, at the smallest stand-alone optimum, as the
natural outcome (§3.2), and Fact 5 (§5) compares that outcome as agents are added.

## References

* H. R. Varian, "System Reliability and Free Riding", in *Economics of Information Security*,
  Springer, 2004; numbering of the author's copy of 30 November 2004 (the version read): §2,
  §3.1 (Fact 1), §3.2, §4.1 (Fact 3) and §5 (Fact 5).
-/

@[expose] public section

open Finset MathlibExt.GameTheory MathlibExt.Economics.SystemReliability
open Set (Ici Ioi mem_Ici)
open scoped NNReal

namespace Domains.Economics.Externalities.VarianTotalEffort

variable {ι : Type*}

/-- **Socially optimal effort profile.** For a finite nonempty set of agents, a feasible effort
profile is socially optimal if it minimizes the sum of the agents' expected costs over all
feasible effort profiles.

Source: H. R. Varian, "System Reliability and Free Riding", in *Economics of Information
Security*, Springer, 2004, §§2 and 4.1 (author's copy dated 30 November 2004). For two agents
with efforts $x_1,x_2$, benefits $v_1,v_2$, unit costs $c_1,c_2$, effort aggregator $F$ and
reliability function $P$, Varian maximizes the social payoff
$P(F(x_1,x_2))(v_1+v_2)-c_1x_1-c_2x_2$. The finite-agent cost formulation is given here. -/
def IsSocialOptimum [Fintype ι] [Nonempty ι] (G : Params ι) (y : ι → ℝ≥0) : Prop :=
  ∀ z : ι → ℝ≥0, ∑ i, cost G i y ≤ ∑ i, cost G i z

-- The stand-alone cost of agent `i` at aggregate `t`.
private noncomputable def saCost (G : Params ι) (i : ι) (t : ℝ) : ℝ :=
  G.v i * (1 - G.P t) + G.c i * t

private theorem strictConvexOn_saCost {G : Params ι} (hconc : StrictConcaveOn ℝ (Ici 0) G.P)
    (i : ι) : StrictConvexOn ℝ (Ici 0) (saCost G i) := by
  refine ⟨convex_Ici 0, fun a ha b hb hab s t hs ht hst => ?_⟩
  have h := hconc.2 ha hb hab hs ht hst
  simp only [smul_eq_mul] at h ⊢
  have key : s * saCost G i a + t * saCost G i b - saCost G i (s * a + t * b) =
      G.v i * (G.P (s * a + t * b) - (s * G.P a + t * G.P b)) + G.v i * (s + t - 1) := by
    simp only [saCost]; ring
  rw [hst, sub_self, mul_zero, add_zero] at key
  have := mul_pos (G.v_pos i) (sub_pos.2 h)
  linarith

-- A stand-alone optimum is the strict minimizer of the stand-alone cost on `[0, ∞)`.
private theorem saCost_lt_of_ne {G : Params ι} (hconc : StrictConcaveOn ℝ (Ici 0) G.P) {i : ι}
    {z : ℝ≥0} (hz : IsStandaloneOptimum G i z) {t : ℝ} (ht : 0 ≤ t) (hne : t ≠ z) :
    saCost G i z < saCost G i t := by
  have hm : (0 : ℝ) ≤ 1 / 2 * (z : ℝ) + 1 / 2 * t := by positivity
  have h1 := (strictConvexOn_saCost hconc i).2 (mem_Ici.2 z.coe_nonneg) (mem_Ici.2 ht)
    (Ne.symm hne) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h2 : saCost G i z ≤ saCost G i (1 / 2 * (z : ℝ) + 1 / 2 * t) := hz ⟨_, hm⟩
  simp only [smul_eq_mul] at h1
  linarith

-- Right of a stand-alone optimum the stand-alone cost is nondecreasing.
private theorem saCost_le_of_le {G : Params ι} (hconc : StrictConcaveOn ℝ (Ici 0) G.P) {i : ι}
    {z : ℝ≥0} (hz : IsStandaloneOptimum G i z) {a b : ℝ} (hza : (z : ℝ) ≤ a) (hab : a ≤ b) :
    saCost G i a ≤ saCost G i b := by
  have hb : (0 : ℝ) ≤ b := z.coe_nonneg.trans (hza.trans hab)
  have h := (strictConvexOn_saCost hconc i).convexOn.le_on_segment (mem_Ici.2 z.coe_nonneg)
    (mem_Ici.2 hb) (by rw [segment_eq_Icc (hza.trans hab)]; exact ⟨hza, hab⟩)
  exact h.trans (max_le (hz ⟨b, hb⟩) le_rfl)

-- Left of a stand-alone optimum the stand-alone cost is nonincreasing.
private theorem saCost_le_of_le' {G : Params ι} (hconc : StrictConcaveOn ℝ (Ici 0) G.P) {i : ι}
    {z : ℝ≥0} (hz : IsStandaloneOptimum G i z) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbz : b ≤ z) : saCost G i b ≤ saCost G i a := by
  have h := (strictConvexOn_saCost hconc i).convexOn.le_on_segment (mem_Ici.2 ha)
    (mem_Ici.2 z.coe_nonneg) (by rw [segment_eq_Icc (hab.trans hbz)]; exact ⟨hab, hbz⟩)
  exact h.trans (max_le le_rfl (hz ⟨a, ha⟩))

-- Strictly right of a stand-alone optimum the stand-alone cost is increasing.
private theorem saCost_lt_of_le_of_lt {G : Params ι} (hconc : StrictConcaveOn ℝ (Ici 0) G.P)
    {i : ι} {z : ℝ≥0} (hz : IsStandaloneOptimum G i z) {a b : ℝ} (hza : (z : ℝ) ≤ a)
    (hab : a < b) : saCost G i a < saCost G i b := by
  have hb : (0 : ℝ) ≤ b := z.coe_nonneg.trans (hza.trans hab.le)
  rcases hza.eq_or_lt with h | h
  · rw [← h]; exact saCost_lt_of_ne hconc hz hb (by rw [← h] at hab; exact hab.ne')
  · have h1 := (strictConvexOn_saCost hconc i).lt_on_openSegment (mem_Ici.2 z.coe_nonneg)
      (mem_Ici.2 hb) (h.trans hab).ne (by rw [openSegment_eq_Ioo (h.trans hab)]; exact ⟨h, hab⟩)
    exact h1.trans_le (max_le (hz ⟨b, hb⟩) le_rfl)

-- Best responses to the others' total effort `s`: the aggregate becomes `max s z`.
private theorem minimizes_iff {G : Params ι} (hconc : StrictConcaveOn ℝ (Ici 0) G.P) {i : ι}
    {z : ℝ≥0} (hz : IsStandaloneOptimum G i z) {s w : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w) :
    (∀ t : ℝ, 0 ≤ t → saCost G i (s + w) ≤ saCost G i (s + t)) ↔ s + w = max s z := by
  constructor
  · intro h
    by_contra hne
    have hlt : saCost G i (max s z) < saCost G i (s + w) := by
      rcases le_total (z : ℝ) s with hzs | hsz
      · rw [max_eq_left hzs] at hne ⊢
        exact saCost_lt_of_le_of_lt hconc hz hzs
          (lt_of_le_of_ne (le_add_of_nonneg_right hw) (Ne.symm hne))
      · rw [max_eq_right hsz] at hne ⊢
        exact saCost_lt_of_ne hconc hz (by linarith) hne
    have := h (max s z - s) (sub_nonneg.2 (le_max_left _ _))
    rw [add_sub_cancel] at this
    linarith
  · intro h t ht
    rw [h]
    rcases le_total (z : ℝ) s with hzs | hsz
    · rw [max_eq_left hzs]; exact saCost_le_of_le hconc hz hzs (by linarith)
    · rw [max_eq_right hsz]; exact hz ⟨s + t, by positivity⟩

section Game

variable [Fintype ι] [Nonempty ι] [DecidableEq ι]

-- The others' total effort.
private noncomputable def others (x : ι → ℝ≥0) (i : ι) : ℝ := ∑ j ∈ univ.erase i, (x j : ℝ)

omit [Nonempty ι] in
private theorem others_add (x : ι → ℝ≥0) (i : ι) : others x i + x i = ∑ j, (x j : ℝ) := by
  rw [others, add_comm]
  exact add_sum_erase _ (fun j => (x j : ℝ)) (mem_univ i)

omit [Nonempty ι] in
private theorem sum_update (g : ι → ℝ) (x : ι → ℝ≥0) (i : ι) (w : ℝ≥0) :
    ∑ j, g j * (Function.update x i w j : ℝ) = ∑ j ∈ univ.erase i, g j * (x j : ℝ) + g i * w := by
  rw [← add_sum_erase _ _ (mem_univ i), Function.update_self, add_comm]
  congr 1
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

private theorem isBestResponse_iff {G : Params ι}
    (hagg : G.agg = .totalEffort) (x : ι → ℝ≥0) (i : ι) :
    (game G).IsBestResponse i x (x i) ↔
      ∀ t : ℝ, 0 ≤ t → saCost G i (others x i + x i) ≤ saCost G i (others x i + t) := by
  have key : ∀ t : ℝ≥0, (game G).payoff i (Function.update x i t) =
      -(saCost G i (others x i + t) - G.c i * others x i) := fun t => by
    have hs := sum_update (fun _ => (1 : ℝ)) x i t
    simp only [one_mul] at hs
    have hagg' : ∀ y : ι → ℝ, G.agg.eval y = ∑ j, y j := fun y => by rw [hagg]; rfl
    change -cost G i _ = _
    rw [cost, hagg', hs, Function.update_self]
    simp only [saCost, others]
    ring
  simp only [StrategicGame.IsBestResponse, key]
  constructor
  · intro h t ht
    lift t to ℝ≥0 using ht
    have := h t
    linarith
  · intro h t
    have := h t t.2
    linarith

-- A Nash equilibrium of the total-effort game: every agent's effort brings the aggregate to
-- `max s (xbar i)`, where `s` is the others' total effort.
private theorem isNash_iff_forall {G : Params ι} (hagg : G.agg = .totalEffort)
    (hconc : StrictConcaveOn ℝ (Ici 0) G.P) {xbar : ι → ℝ≥0}
    (hxbar : ∀ i, IsStandaloneOptimum G i (xbar i)) (x : ι → ℝ≥0) :
    (game G).IsNash x ↔
      ∀ i, ∑ j, (x j : ℝ) = max (∑ j, (x j : ℝ) - x i) (xbar i) := by
  refine forall_congr' fun i => ?_
  have hs : 0 ≤ others x i := sum_nonneg fun j _ => (x j).coe_nonneg
  rw [isBestResponse_iff hagg, minimizes_iff hconc (hxbar i) hs (x i).coe_nonneg, others_add,
    ← others_add x i, add_sub_cancel_right]

omit [Nonempty ι] [DecidableEq ι] in
-- The aggregate condition, agent by agent, is the aggregate condition for the largest
-- stand-alone optimum.
private theorem forall_eq_max_iff {x xbar : ι → ℝ} {M : ℝ} (hx : ∀ i, 0 ≤ x i)
    (hxbar : ∀ i, 0 ≤ xbar i) (hle : ∀ i, xbar i ≤ M) (hex : ∃ k, xbar k = M) :
    (∀ i, ∑ j, x j = max (∑ j, x j - x i) (xbar i)) ↔
      ∑ j, x j = M ∧ ∀ i, 0 < x i → xbar i = M := by
  constructor
  · intro h
    have hge : ∀ i, xbar i ≤ ∑ j, x j := fun i => (h i).symm ▸ le_max_right _ _
    have hact : ∀ i, 0 < x i → xbar i = ∑ j, x j := fun i hi => by
      have := h i
      rcases le_total (∑ j, x j - x i) (xbar i) with h' | h'
      · rw [max_eq_right h'] at this; exact this.symm
      · rw [max_eq_left h'] at this; linarith
    obtain ⟨k, hk⟩ := hex
    have hsum : ∑ j, x j = M := by
      by_cases hpos : ∃ i, 0 < x i
      · obtain ⟨i, hi⟩ := hpos
        exact le_antisymm ((hact i hi) ▸ hle i) (hk ▸ hge k)
      · simp only [not_exists, not_lt] at hpos
        have h0 : ∑ j, x j = 0 := sum_eq_zero fun j _ => le_antisymm (hpos j) (hx j)
        exact le_antisymm (h0 ▸ hk ▸ hxbar k) (hk ▸ h0 ▸ hge k)
    exact ⟨hsum, fun i hi => (hact i hi).trans hsum⟩
  · rintro ⟨hsum, hact⟩ i
    rcases (hx i).eq_or_lt with h0 | hpos
    · rw [← h0, sub_zero, max_eq_left (hsum ▸ hle i)]
    · rw [hact i hpos, ← hsum, max_eq_right (by linarith)]

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
-- A function with a derivative at `a`, minimal at `a` among `t ≥ a`, has nonnegative derivative.
private theorem deriv_nonneg_of_forall_le {φ : ℝ → ℝ} {a d : ℝ} (hd : HasDerivAt φ d a)
    (h : ∀ t, a ≤ t → φ a ≤ φ t) : 0 ≤ d := by
  have hmin : IsLocalMinOn φ (Ici a) a := (isMinOn_iff.2 fun t ht => h t ht).isLocalMinOn
  have h1 : (1 : ℝ) ∈ posTangentConeAt (Ici a) a :=
    mem_posTangentConeAt_of_segment_subset (by
      rw [segment_eq_Icc (by linarith)]; exact Set.Icc_subset_Ici_self)
  simpa using hmin.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt h1

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
private theorem hasDerivAt_saCost {G : Params ι} {i : ι} {t p : ℝ} (hP : HasDerivAt G.P p t) :
    HasDerivAt (saCost G i) (G.v i * -p + G.c i) t := by
  have h3 : HasDerivAt (fun y => G.v i * (1 - G.P y) + G.c i * id y) _ t :=
    ((hP.const_sub 1).const_mul (G.v i)).add ((hasDerivAt_id t).const_mul (G.c i))
  convert h3 using 1
  · funext y; simp [saCost]
  · ring

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
-- At a positive stand-alone optimum, the first-order condition `v i * P' = c i` holds.
private theorem foc {G : Params ι} {i : ι} {z : ℝ≥0} (hz : IsStandaloneOptimum G i z)
    (hpos : 0 < (z : ℝ)) {p : ℝ} (hP : HasDerivAt G.P p z) : G.v i * p = G.c i := by
  have hmin : IsLocalMin (saCost G i) z :=
    Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun t ht => hz ⟨t, le_of_lt ht⟩
  have := hmin.hasDerivAt_eq_zero (hasDerivAt_saCost hP)
  linarith

omit [DecidableEq ι] in
-- An agent whose stand-alone optimum is the largest one, and positive, has the largest
-- benefit-cost ratio.
private theorem ratio_le_of_eq_sup' {G : Params ι} (hconc : StrictConcaveOn ℝ (Ici 0) G.P)
    (hdiff : DifferentiableOn ℝ G.P (Ici 0)) {xbar : ι → ℝ≥0}
    (hxbar : ∀ i, IsStandaloneOptimum G i (xbar i)) {i : ι}
    (hi : xbar i = univ.sup' univ_nonempty xbar) (hpos : 0 < (xbar i : ℝ)) (j : ι) :
    G.v j / G.c j ≤ G.v i / G.c i := by
  obtain ⟨p, hP⟩ : ∃ p, HasDerivAt G.P p (xbar i) :=
    ⟨_, (hdiff.differentiableAt (Ici_mem_nhds hpos)).hasDerivAt⟩
  have hci := foc (hxbar i) hpos hP
  have hj : (xbar j : ℝ) ≤ xbar i := by
    rw [hi]; exact_mod_cast le_sup' xbar (mem_univ j)
  have hcj := deriv_nonneg_of_forall_le (hasDerivAt_saCost (i := j) hP)
    fun t ht => saCost_le_of_le hconc (hxbar j) hj ht
  rw [div_le_div_iff₀ (G.c_pos j) (G.c_pos i)]
  nlinarith [G.v_pos i, G.v_pos j]

omit [DecidableEq ι] in
-- When the largest stand-alone optimum is positive, every agent with the largest
-- benefit-cost ratio attains it.
private theorem eq_sup'_of_ratio {G : Params ι} (hconc : StrictConcaveOn ℝ (Ici 0) G.P)
    (hdiff : DifferentiableOn ℝ G.P (Ici 0)) {xbar : ι → ℝ≥0}
    (hxbar : ∀ i, IsStandaloneOptimum G i (xbar i))
    (hM : 0 < ((univ.sup' univ_nonempty xbar : ℝ≥0) : ℝ)) {i : ι}
    (hi : ∀ j, G.v j / G.c j ≤ G.v i / G.c i) : xbar i = univ.sup' univ_nonempty xbar := by
  obtain ⟨k, -, hk⟩ := exists_mem_eq_sup' univ_nonempty xbar
  have hk' : xbar k = univ.sup' univ_nonempty xbar := hk.symm
  have hrk := ratio_le_of_eq_sup' hconc hdiff hxbar hk' (hk' ▸ hM)
  have hratio : G.v i * G.c k = G.v k * G.c i := by
    have := le_antisymm (hi k) (hrk i)
    rw [div_eq_div_iff (G.c_pos k).ne' (G.c_pos i).ne'] at this
    linarith
  have e : ∀ t, G.v i * saCost G k t = G.v k * saCost G i t := fun t => by
    simp only [saCost]; linear_combination t * hratio
  have hopt : ∀ w : ℝ≥0, saCost G k (xbar i) ≤ saCost G k w := fun w => by
    have h1 : saCost G i (xbar i) ≤ saCost G i w := hxbar i w
    refine le_of_mul_le_mul_left ?_ (G.v_pos i)
    rw [e, e]
    exact mul_le_mul_of_nonneg_left h1 (G.v_pos k).le
  rw [← hk']
  by_contra hne
  have := saCost_lt_of_ne hconc (hxbar k) (xbar i).coe_nonneg
    (fun h => hne (NNReal.coe_injective h))
  exact absurd (hopt (xbar k)) (not_le.2 this)

/-- **Equilibria of a total-effort reliability game.** Let the reliability `P` be strictly
concave and differentiable on `[0, ∞)`, and let `xbar i` be a stand-alone optimum of each agent
`i`. In the total-effort game, an effort profile `x` is a pure Nash equilibrium if and only if
the aggregate effort `∑ i, x i` is the largest stand-alone optimum `max_i xbar i` and every agent
exerting positive effort has the largest benefit-cost ratio `v i / c i`.

Source's version: for two agents, Varian finds that system reliability is determined by the agent
with the highest benefit-cost ratio, all other agents free riding on it.

Source: H. R. Varian, "System Reliability and Free Riding", in *Economics of Information
Security*, Springer, 2004; numbering of the author's copy of 30 November 2004 (the version
read): §3.1 (Fact 1); the case of other numbers of agents is derived here. -/
theorem isNash_iff {G : Params ι} (hagg : G.agg = .totalEffort)
    (hconc : StrictConcaveOn ℝ (Ici 0) G.P) (hdiff : DifferentiableOn ℝ G.P (Ici 0))
    {xbar : ι → ℝ≥0} (hxbar : ∀ i, IsStandaloneOptimum G i (xbar i)) (x : ι → ℝ≥0) :
    (game G).IsNash x ↔ ∑ i, x i = univ.sup' univ_nonempty xbar ∧
      ∀ i, 0 < x i → ∀ j, G.v j / G.c j ≤ G.v i / G.c i := by
  set M := univ.sup' univ_nonempty xbar with hMdef
  have hle : ∀ i, (xbar i : ℝ) ≤ M := fun i => by exact_mod_cast le_sup' xbar (mem_univ i)
  have hex : ∃ k, (xbar k : ℝ) = M := by
    obtain ⟨k, -, hk⟩ := exists_mem_eq_sup' univ_nonempty xbar
    exact ⟨k, by rw [hMdef, hk]⟩
  rw [isNash_iff_forall hagg hconc hxbar, forall_eq_max_iff (fun i => (x i).coe_nonneg)
    (fun i => (xbar i).coe_nonneg) hle hex, ← NNReal.coe_sum, NNReal.coe_inj]
  refine and_congr_right fun hsum => forall_congr' fun i => imp_congr_right fun hi => ?_
  have hM : 0 < (M : ℝ) := by
    rw [← hsum, NNReal.coe_sum]
    exact lt_of_lt_of_le (by exact_mod_cast hi) (single_le_sum (fun j _ => (x j).coe_nonneg)
      (mem_univ i))
  constructor
  · intro h
    exact ratio_le_of_eq_sup' hconc hdiff hxbar (NNReal.coe_injective h) (h ▸ hM)
  · intro h
    exact congrArg _ (eq_sup'_of_ratio hconc hdiff hxbar hM h)

/-- **A single agent provides all the effort.** Let the reliability `P` be strictly concave and
differentiable on `[0, ∞)`, let `xbar i` be a stand-alone optimum of each agent `i`, and let agent
`k` alone have the largest benefit-cost ratio. In the total-effort game, a profile is a pure Nash
equilibrium if and only if agent `k` exerts the effort `max_i xbar i` and every other agent
exerts none.

Source's version: for two agents, Varian finds a unique equilibrium in which only one agent
contributes effort, except in the degenerate case of equal benefit-cost ratios.

Source: H. R. Varian, "System Reliability and Free Riding", in *Economics of Information
Security*, Springer, 2004; numbering of the author's copy of 30 November 2004 (the version
read): §3.1; the case of other numbers of agents is derived here. -/
theorem isNash_iff_eq_single {G : Params ι} (hagg : G.agg = .totalEffort)
    (hconc : StrictConcaveOn ℝ (Ici 0) G.P) (hdiff : DifferentiableOn ℝ G.P (Ici 0))
    {xbar : ι → ℝ≥0} (hxbar : ∀ i, IsStandaloneOptimum G i (xbar i)) {k : ι}
    (hk : ∀ j, j ≠ k → G.v j / G.c j < G.v k / G.c k) (x : ι → ℝ≥0) :
    (game G).IsNash x ↔ x = Pi.single k (univ.sup' univ_nonempty xbar) := by
  rw [isNash_iff hagg hconc hdiff hxbar]
  constructor
  · rintro ⟨hsum, hact⟩
    have hzero : ∀ j, j ≠ k → x j = 0 := fun j hj => by
      by_contra h
      exact absurd (hact j (pos_iff_ne_zero.2 h) k) (not_le.2 (hk j hj))
    have hxk : x k = univ.sup' univ_nonempty xbar := by
      rw [← hsum, ← add_sum_erase _ _ (mem_univ k), sum_eq_zero fun j hj =>
        hzero j (ne_of_mem_erase hj), add_zero]
    funext j
    rcases eq_or_ne j k with rfl | hj
    · rw [Pi.single_eq_same, hxk]
    · rw [Pi.single_eq_of_ne hj, hzero j hj]
  · rintro rfl
    refine ⟨by rw [sum_pi_single']; simp, fun i hi j => ?_⟩
    have hik : i = k := by
      by_contra h
      rw [Pi.single_eq_of_ne h] at hi
      exact lt_irrefl _ hi
    subst hik
    rcases eq_or_ne j i with rfl | hj
    · exact le_rfl
    · exact (hk j hj).le

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
-- With a reliability continuous on `[0, ∞)`, every agent has a stand-alone optimum.
private theorem exists_isStandaloneOptimum {G : Params ι} (hcont : ContinuousOn G.P (Ici 0))
    (i : ι) : ∃ z : ℝ≥0, IsStandaloneOptimum G i z := by
  set K := G.v i / G.c i
  have hK : 0 ≤ K := div_nonneg (G.v_pos i).le (G.c_pos i).le
  have hcs : ContinuousOn (saCost G i) (Set.Icc 0 K) :=
    (continuousOn_const.mul (continuousOn_const.sub (hcont.mono Set.Icc_subset_Ici_self))).add
      (continuousOn_const.mul continuousOn_id)
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hK) hcs
  refine ⟨⟨z, hz.1⟩, fun w => ?_⟩
  change saCost G i z ≤ saCost G i w
  rcases le_total (w : ℝ) K with hw | hw
  · exact hmin ⟨w.coe_nonneg, hw⟩
  · have h0 : saCost G i z ≤ saCost G i 0 := hmin ⟨le_rfl, hK⟩
    have hP0 := (G.P_mem_Icc 0).1
    have hPw := (G.P_mem_Icc w).2
    have hcK : G.c i * K = G.v i := by
      simp only [K]; field_simp [(G.c_pos i).ne']
    have : G.c i * K ≤ G.c i * w := mul_le_mul_of_nonneg_left hw (G.c_pos i).le
    simp only [saCost, mul_zero, add_zero] at h0 ⊢
    nlinarith [G.v_pos i, G.c_pos i]

omit [DecidableEq ι] in
-- The total expected cost under total effort.
private theorem sum_cost {G : Params ι} (hagg : G.agg = .totalEffort) (y : ι → ℝ≥0) :
    ∑ i, cost G i y = (∑ i, G.v i) * (1 - G.P (∑ j, (y j : ℝ))) + ∑ i, G.c i * y i := by
  have hagg' : ∀ f : ι → ℝ, G.agg.eval f = ∑ j, f j := fun f => by rw [hagg]; rfl
  simp only [cost, hagg', sum_add_distrib, sum_mul]

omit [Nonempty ι] in
-- Raising one agent's effort by `δ`.
private theorem sum_update_add (g : ι → ℝ) (y : ι → ℝ≥0) (k : ι) (δ : ℝ≥0) :
    ∑ j, g j * (Function.update y k (y k + δ) j : ℝ) = ∑ j, g j * (y j : ℝ) + g k * δ := by
  rw [sum_update, ← add_sum_erase _ _ (mem_univ k)]
  push_cast
  ring

/-- **Free riding lowers total effort.** Let the reliability `P` be strictly concave and
differentiable on `[0, ∞)`. In the total-effort game, the aggregate effort `∑ i, x i` of a pure
Nash equilibrium `x` is at most the aggregate effort `∑ i, y i` of a socially optimal profile
`y`, and strictly smaller when there are at least two agents and `0 < ∑ i, y i`.

Source's version: for two agents, Varian finds that there is always too little effort in the Nash
equilibrium as compared with the optimum.

Source: H. R. Varian, "System Reliability and Free Riding", in *Economics of Information
Security*, Springer, 2004; numbering of the author's copy of 30 November 2004 (the version
read): §4.1 (Fact 3); the case of other numbers of agents is derived here. -/
theorem sum_le_sum_of_isNash_of_isSocialOptimum {G : Params ι} (hagg : G.agg = .totalEffort)
    (hconc : StrictConcaveOn ℝ (Ici 0) G.P) (hdiff : DifferentiableOn ℝ G.P (Ici 0))
    {x y : ι → ℝ≥0} (hx : (game G).IsNash x) (hy : IsSocialOptimum G y) :
    ∑ i, x i ≤ ∑ i, y i ∧ (1 < Fintype.card ι → 0 < ∑ i, y i → ∑ i, x i < ∑ i, y i) := by
  choose xbar hxbar using exists_isStandaloneOptimum hdiff.continuousOn
  obtain ⟨hsum, -⟩ := (isNash_iff hagg hconc hdiff hxbar x).1 hx
  set S : ℝ := ∑ j, (y j : ℝ) with hS
  have hV : ∀ k, G.v k ≤ ∑ i, G.v i := fun k =>
    single_le_sum (fun i _ => (G.v_pos i).le) (mem_univ k)
  -- Every stand-alone optimum is at most the socially optimal effort.
  have hle : ∀ k, (xbar k : ℝ) ≤ S := fun k => by
    by_contra hlt
    push Not at hlt
    set δ : ℝ≥0 := ⟨xbar k - S, by linarith⟩
    have hz := hy (Function.update y k (y k + δ))
    have h1 := sum_update_add (fun _ => (1 : ℝ)) y k δ
    have h2 := sum_update_add G.c y k δ
    simp only [one_mul] at h1
    rw [sum_cost hagg, sum_cost hagg, h1, h2, ← hS] at hz
    have hSd : S + (δ : ℝ) = xbar k := by change S + ((xbar k : ℝ) - S) = xbar k; ring
    rw [hSd] at hz
    have hstrict := saCost_lt_of_ne hconc (hxbar k) (sum_nonneg fun j _ => (y j).coe_nonneg)
      hlt.ne
    have hmono := G.monotone_P hlt.le
    simp only [saCost] at hstrict
    have hδ : (δ : ℝ) = xbar k - S := rfl
    rw [← hS] at hstrict
    rw [hδ] at hz
    nlinarith [mul_nonneg (sub_nonneg.2 (hV k)) (sub_nonneg.2 hmono)]
  have hMS : ((univ.sup' univ_nonempty xbar : ℝ≥0) : ℝ) ≤ S := by
    obtain ⟨k, -, hk⟩ := exists_mem_eq_sup' univ_nonempty xbar
    rw [hk]; exact hle k
  have hxS : (∑ i, (x i : ℝ)) = ((univ.sup' univ_nonempty xbar : ℝ≥0) : ℝ) := by
    rw [← NNReal.coe_sum, hsum]
  refine ⟨by rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_sum, hxS]; exact hMS,
    fun hcard hpos => ?_⟩
  rw [← NNReal.coe_lt_coe, NNReal.coe_sum, NNReal.coe_sum, hxS]
  have hSpos : 0 < S := by rw [hS, ← NNReal.coe_sum]; exact_mod_cast hpos
  refine lt_of_le_of_ne hMS fun heq => ?_
  obtain ⟨k, -, hk⟩ := exists_mem_eq_sup' univ_nonempty xbar
  have hkS : (xbar k : ℝ) = S := by rw [← hk]; exact heq
  obtain ⟨p, hP⟩ : ∃ p, HasDerivAt G.P p S :=
    ⟨_, (hdiff.differentiableAt (Ici_mem_nhds hSpos)).hasDerivAt⟩
  have hck : G.v k * p = G.c k := foc (hxbar k) (hkS ▸ hSpos) (hkS ▸ hP)
  -- Raising agent `k`'s effort cannot lower the total cost.
  have hsoc := deriv_nonneg_of_forall_le (φ := fun t => (∑ i, G.v i) * (1 - G.P t) + G.c k * t)
    ((((hP.const_sub 1).const_mul _).add ((hasDerivAt_id S).const_mul (G.c k)))) fun t ht => by
    set δ : ℝ≥0 := ⟨t - S, by linarith⟩
    have hz := hy (Function.update y k (y k + δ))
    have h1 := sum_update_add (fun _ => (1 : ℝ)) y k δ
    have h2 := sum_update_add G.c y k δ
    simp only [one_mul] at h1
    rw [sum_cost hagg, sum_cost hagg, h1, h2, ← hS] at hz
    have hSd : S + (δ : ℝ) = t := by change S + (t - S) = t; ring
    rw [hSd] at hz
    have hδ : (δ : ℝ) = t - S := rfl
    change (∑ i, G.v i) * (1 - G.P S) + G.c k * S ≤ (∑ i, G.v i) * (1 - G.P t) + G.c k * t
    rw [hδ] at hz
    linarith
  have hVk : G.v k < ∑ i, G.v i := by
    rw [← add_sum_erase _ _ (mem_univ k)]
    have hne : (univ.erase k).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_univ k), card_univ]; omega
    linarith [sum_pos (fun i _ => G.v_pos i) hne]
  have hp : 0 < p := by
    have := G.c_pos k
    rw [← hck] at this
    exact pos_of_mul_pos_right this (G.v_pos k).le
  nlinarith [mul_pos (sub_pos.2 hVk) hp]

/-- **Adding agents under total effort.** Let the game `G'` on the agents `ι'` extend the game
`G` on `ι` along an embedding `e : ι ↪ ι'`: same reliability `P`, strictly concave and
differentiable on `[0, ∞)`, and the same benefits and unit costs for the agents of `ι`. If both
games use total effort, the reliability `P (∑ i, x i)` at a pure Nash equilibrium `x` of `G` is
at most the reliability `P (∑ i, x' i)` at any pure Nash equilibrium `x'` of `G'`.

Source's version: for agents with equal benefits, Varian finds that systems become increasingly
reliable as the number of agents increases in the total-effort case.

Source: H. R. Varian, "System Reliability and Free Riding", in *Economics of Information
Security*, Springer, 2004; numbering of the author's copy of 30 November 2004 (the version
read): §5 (Fact 5); the case of unequal benefits is derived here. -/
theorem reliability_le_of_embedding_totalEffort {ι' : Type*} [Fintype ι'] [Nonempty ι']
    [DecidableEq ι'] {G : Params ι} {G' : Params ι'} (e : ι ↪ ι')
    (hagg : G.agg = .totalEffort) (hagg' : G'.agg = .totalEffort) (hP : G'.P = G.P)
    (hv : ∀ i, G'.v (e i) = G.v i) (hc : ∀ i, G'.c (e i) = G.c i)
    (hconc : StrictConcaveOn ℝ (Ici 0) G.P) (hdiff : DifferentiableOn ℝ G.P (Ici 0))
    {x : ι → ℝ≥0} {x' : ι' → ℝ≥0} (hx : (game G).IsNash x) (hx' : (game G').IsNash x') :
    G.P (G.agg.eval fun i => (x i : ℝ)) ≤ G'.P (G'.agg.eval fun i => (x' i : ℝ)) := by
  have hconc' : StrictConcaveOn ℝ (Ici 0) G'.P := hP ▸ hconc
  have hdiff' : DifferentiableOn ℝ G'.P (Ici 0) := hP ▸ hdiff
  choose xbar' hxbar' using exists_isStandaloneOptimum hdiff'.continuousOn
  have hxbar : ∀ i, IsStandaloneOptimum G i (xbar' (e i)) := fun i w => by
    have := hxbar' (e i) w; rwa [hP, hv, hc] at this
  have h1 := ((isNash_iff hagg hconc hdiff hxbar x).1 hx).1
  have h2 := ((isNash_iff hagg' hconc' hdiff' hxbar' x').1 hx').1
  have e1 : G.agg.eval (fun i => (x i : ℝ)) = ((∑ i, x i : ℝ≥0) : ℝ) := by
    rw [hagg, NNReal.coe_sum]; rfl
  have e2 : G'.agg.eval (fun i => (x' i : ℝ)) = ((∑ i, x' i : ℝ≥0) : ℝ) := by
    rw [hagg', NNReal.coe_sum]; rfl
  rw [e1, e2, h1, h2, hP]
  exact G.monotone_P (by exact_mod_cast sup'_le _ _ fun i _ => le_sup' xbar' (mem_univ (e i)))

/-- **Adding agents under weakest link.** Let the game `G'` on the agents `ι'` extend the game
`G` on `ι` along an embedding `e : ι ↪ ι'`: same reliability `P`, strictly concave and
differentiable on `[0, ∞)`, and the same benefits and unit costs for the agents of `ι`. Let both
games use the weakest link and let `xbar i` be a stand-alone optimum of each agent `i` of `G`.
Then the profile where every agent of `G` exerts `min_i xbar i` is a pure Nash equilibrium of
`G`, and its reliability `P (min_i xbar i)` is at least the reliability `P (min_i x' i)` of every
pure Nash equilibrium `x'` of `G'`.

Source's version: for agents with equal benefits, Varian finds that systems become increasingly
unreliable as the number of agents increases in the weakest-link case, taking the largest
equilibrium as the outcome.

Source: H. R. Varian, "System Reliability and Free Riding", in *Economics of Information
Security*, Springer, 2004; numbering of the author's copy of 30 November 2004 (the version
read): §3.2 and §5 (Fact 5); the case of unequal benefits is derived here. -/
theorem reliability_le_of_embedding_weakestLink {ι' : Type*} [Fintype ι'] [Nonempty ι']
    [DecidableEq ι'] {G : Params ι} {G' : Params ι'} (e : ι ↪ ι')
    (hagg : G.agg = .weakestLink) (hagg' : G'.agg = .weakestLink) (hP : G'.P = G.P)
    (hv : ∀ i, G'.v (e i) = G.v i) (hc : ∀ i, G'.c (e i) = G.c i)
    (hconc : StrictConcaveOn ℝ (Ici 0) G.P) (hdiff : DifferentiableOn ℝ G.P (Ici 0))
    {xbar : ι → ℝ≥0} (hxbar : ∀ i, IsStandaloneOptimum G i (xbar i)) :
    (game G).IsNash (fun _ => univ.inf' univ_nonempty xbar) ∧
      ∀ x' : ι' → ℝ≥0, (game G').IsNash x' →
        G'.P (G'.agg.eval fun i => (x' i : ℝ)) ≤
          G.P (G.agg.eval fun _ : ι => ((univ.inf' univ_nonempty xbar : ℝ≥0) : ℝ)) := by
  have hconc' : StrictConcaveOn ℝ (Ici 0) G'.P := hP ▸ hconc
  have hdiff' : DifferentiableOn ℝ G'.P (Ici 0) := hP ▸ hdiff
  choose xbar' hxbar' using exists_isStandaloneOptimum hdiff'.continuousOn
  -- The stand-alone optimum of an agent of `G` is the same in `G'`.
  have hsame : ∀ i, xbar' (e i) = xbar i := fun i => by
    have h' : IsStandaloneOptimum G i (xbar' (e i)) := fun w => by
      have := hxbar' (e i) w; rwa [hP, hv, hc] at this
    by_contra hne
    have h1 := saCost_lt_of_ne hconc (hxbar i) (xbar' (e i)).coe_nonneg
      (fun h => hne (NNReal.coe_injective h))
    exact absurd (h' (xbar i)) (not_le.2 h1)
  have ev : ∀ f : ι → ℝ, G.agg.eval f = univ.inf' univ_nonempty f := fun f => by rw [hagg]; rfl
  have ev' : ∀ f : ι' → ℝ, G'.agg.eval f = univ.inf' univ_nonempty f := fun f => by
    rw [hagg']; rfl
  set mN : ℝ≥0 := univ.inf' univ_nonempty xbar with hmN
  have hmle : ∀ i, (mN : ℝ) ≤ xbar i := fun i => by exact_mod_cast inf'_le _ (mem_univ i)
  -- Every equilibrium aggregate of `G'` is at most every stand-alone optimum.
  have hlow : ∀ x' : ι' → ℝ≥0, (game G').IsNash x' → ∀ k,
      univ.inf' univ_nonempty (fun j => (x' j : ℝ)) ≤ xbar' k := fun x' hx' k => by
    set a := univ.inf' univ_nonempty fun j => (x' j : ℝ)
    by_contra hlt
    push Not at hlt
    have ha0 : 0 ≤ a := le_inf' _ _ fun j _ => (x' j).coe_nonneg
    have hb : univ.inf' univ_nonempty (fun j => (Function.update x' k (xbar' k) j : ℝ)) =
        xbar' k := by
      apply le_antisymm
      · exact (inf'_le _ (mem_univ k)).trans_eq (by simp)
      refine le_inf' _ _ fun j _ => ?_
      rcases eq_or_ne j k with rfl | hj
      · simp
      · rw [Function.update_of_ne hj]
        exact hlt.le.trans (inf'_le _ (mem_univ j))
    have hdev := hx' k (xbar' k)
    have hxk : a ≤ x' k := inf'_le _ (mem_univ k)
    have hstrict := saCost_lt_of_ne hconc' (hxbar' k) ha0 hlt.ne'
    change -cost G' k _ ≤ -cost G' k _ at hdev
    simp only [cost, ev', hb, Function.update_self, Function.update_eq_self] at hdev
    simp only [saCost] at hstrict
    nlinarith [G'.c_pos k]
  refine ⟨fun i w => ?_, fun x' hx' => ?_⟩
  · -- The common profile at the smallest stand-alone optimum is an equilibrium of `G`.
    change -cost G i _ ≤ -cost G i _
    have hupd : Function.update (fun _ : ι => mN) i ((fun _ : ι => mN) i) = fun _ => mN :=
      Function.update_eq_self _ _
    rw [hupd, neg_le_neg_iff]
    simp only [cost, ev, inf'_const, Function.update_self]
    set a := univ.inf' univ_nonempty fun j => ((Function.update (fun _ => mN) i w j : ℝ≥0) : ℝ)
    have haw : a ≤ w := (inf'_le _ (mem_univ i)).trans_eq (by simp)
    have hamin : min (w : ℝ) mN ≤ a := le_inf' _ _ fun j _ => by
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [Function.update_of_ne hj]
    by_cases hother : ∃ j, j ≠ i
    · obtain ⟨j, hj⟩ := hother
      have ham : a ≤ mN := (inf'_le _ (mem_univ j)).trans_eq (by simp [Function.update_of_ne hj])
      rcases le_total (w : ℝ) mN with hwm | hmw
      · have hae : a = w := le_antisymm haw (by simpa [min_eq_left hwm] using hamin)
        rw [hae]
        exact saCost_le_of_le' hconc (hxbar i) w.coe_nonneg hwm (hmle i)
      · have hae : a = mN := le_antisymm ham (by simpa [min_eq_right hmw] using hamin)
        rw [hae]
        nlinarith [G.c_pos i]
    · push Not at hother
      have hae : a = w := le_antisymm haw (le_inf' _ _ fun j _ => by rw [hother j]; simp)
      have hme : (mN : ℝ) = xbar i := le_antisymm (hmle i) (by
        exact_mod_cast le_inf' _ _ fun j _ => by rw [hother j])
      rw [hae, hme]
      exact hxbar i w
  · rw [ev, ev', inf'_const, hP]
    obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty xbar
    refine G.monotone_P ?_
    rw [hmN, hi, ← hsame i]
    exact hlow x' hx' (e i)

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
/-- **Exponential reliability.** At a real argument $t$, reliability is $1-\exp(-t)$ if $t\ge 0$
and zero if $t<0$.

Source: introduced here. -/
noncomputable def expReliability (t : ℝ) : ℝ := 1 - Real.exp (-max t 0)

private theorem expReliability_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    expReliability t = 1 - Real.exp (-t) := by
  rw [expReliability, max_eq_left ht]

/-- **Properties of the exponential reliability.** `expReliability` is nondecreasing, takes values
in `[0, 1]`, and is strictly concave and differentiable on `[0, ∞)`.

Source: derived here. -/
theorem expReliability_spec : Monotone expReliability ∧
    (∀ t, expReliability t ∈ Set.Icc (0 : ℝ) 1) ∧ StrictConcaveOn ℝ (Ici 0) expReliability ∧
    DifferentiableOn ℝ expReliability (Ici 0) := by
  refine ⟨fun a b hab =>
      sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg (max_le_max hab le_rfl))) 1,
    fun t => ⟨sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (le_max_right _ _))),
      sub_le_self _ (Real.exp_pos _).le⟩, ⟨convex_Ici 0, fun a ha b hb hab s t hs ht hst => ?_⟩,
    (by fun_prop : Differentiable ℝ fun t : ℝ => 1 - Real.exp (-t)).differentiableOn.congr
      fun t ht => expReliability_of_nonneg ht⟩
  have ha' := mem_Ici.1 ha
  have hb' := mem_Ici.1 hb
  have hsa : (0 : ℝ) ≤ s • a + t • b := by simp only [smul_eq_mul]; positivity
  rw [expReliability_of_nonneg ha', expReliability_of_nonneg hb', expReliability_of_nonneg hsa]
  have h := strictConvexOn_exp.2 (Set.mem_univ (-a)) (Set.mem_univ (-b))
    (neg_injective.ne hab) hs ht hst
  simp only [smul_eq_mul] at h ⊢
  rw [show s * -a + t * -b = -(s * a + t * b) by ring] at h
  linarith

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
/-- **Stand-alone optima under the exponential reliability.** If the reliability is
`expReliability` and agent `i`'s unit cost is at most its benefit, `c i ≤ v i`, then
`log (v i / c i)` is a stand-alone optimum of agent `i`.

Source: derived here. -/
theorem isStandaloneOptimum_log {G : Params ι} (hP : G.P = expReliability) {i : ι}
    (hcv : G.c i ≤ G.v i) :
    IsStandaloneOptimum G i (Real.log (G.v i / G.c i)).toNNReal := by
  intro w
  have hr : 0 < G.v i / G.c i := div_pos (G.v_pos i) (G.c_pos i)
  have hl : 0 ≤ Real.log (G.v i / G.c i) := Real.log_nonneg ((one_le_div (G.c_pos i)).2 hcv)
  rw [Real.coe_toNNReal _ hl, hP, expReliability_of_nonneg hl,
    expReliability_of_nonneg w.coe_nonneg]
  have h1 : Real.exp (-(w : ℝ)) = (G.v i / G.c i)⁻¹ * Real.exp (Real.log (G.v i / G.c i) - w) := by
    rw [← Real.exp_log hr, ← Real.exp_neg, ← Real.exp_add, Real.exp_log hr]; ring_nf
  have h2 : Real.exp (-Real.log (G.v i / G.c i)) = (G.v i / G.c i)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hr]
  have h3 := Real.add_one_le_exp (Real.log (G.v i / G.c i) - w)
  have hvr : G.v i * (G.v i / G.c i)⁻¹ = G.c i := by
    field_simp [(G.v_pos i).ne', (G.c_pos i).ne']
  rw [h1, h2]
  have k1 : G.v i * (1 - (1 - (G.v i / G.c i)⁻¹)) = G.c i := by rw [sub_sub_cancel, hvr]
  have k2 : G.v i * (1 - (1 - (G.v i / G.c i)⁻¹ * Real.exp (Real.log (G.v i / G.c i) - w))) =
      G.c i * Real.exp (Real.log (G.v i / G.c i) - w) := by rw [sub_sub_cancel, ← mul_assoc, hvr]
  rw [k1, k2]
  nlinarith [mul_le_mul_of_nonneg_left h3 (G.c_pos i).le]

/-- **The active agent need not have the lowest cost.** There is a total-effort reliability
game with two agents and a reliability that is strictly concave and differentiable on `[0, ∞)`,
with a pure Nash equilibrium in which an agent exerts positive effort while the other agent has a
strictly lower unit cost of effort.

Source's version: for two agents with `v₂ / c₂ > v₁ / c₁` but `c₁ < c₂`, Varian notes that the
"wrong" agent exerts the effort.

Source: H. R. Varian, "System Reliability and Free Riding", in *Economics of Information
Security*, Springer, 2004; numbering of the author's copy of 30 November 2004 (the version
read): §4.1 (Fact 3). -/
theorem exists_isNash_active_not_cheapest :
    ∃ G : Params (Fin 2), G.agg = .totalEffort ∧ StrictConcaveOn ℝ (Ici 0) G.P ∧
      DifferentiableOn ℝ G.P (Ici 0) ∧
      ∃ x : Fin 2 → ℝ≥0, (game G).IsNash x ∧ ∃ i j, 0 < x i ∧ G.c j < G.c i := by
  let G : Params (Fin 2) :=
    { P := expReliability
      monotone_P := expReliability_spec.1
      P_mem_Icc := expReliability_spec.2.1
      agg := .totalEffort
      v := ![10, 1]
      c := ![2, 1]
      v_pos := Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩
      c_pos := Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩ }
  have hcv : ∀ i, G.c i ≤ G.v i := Fin.forall_fin_two.2 ⟨by norm_num [G], by norm_num [G]⟩
  set xbar : Fin 2 → ℝ≥0 := fun i => (Real.log (G.v i / G.c i)).toNNReal with hxbar_def
  have hxbar : ∀ i, IsStandaloneOptimum G i (xbar i) := fun i =>
    isStandaloneOptimum_log rfl (hcv i)
  have hlog : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have h0 : (xbar 0 : ℝ) = Real.log 5 := by
    rw [hxbar_def, Real.coe_toNNReal _ (by norm_num [G]; exact hlog.le)]; norm_num [G]
  have h1 : xbar 1 = 0 := by
    rw [hxbar_def]; norm_num [G]
  have hsup : univ.sup' univ_nonempty xbar = xbar 0 :=
    le_antisymm (sup'_le _ _ fun b _ => by
      fin_cases b
      · exact le_rfl
      · simp [h1]) (le_sup' _ (mem_univ 0))
  refine ⟨G, rfl, expReliability_spec.2.2.1, expReliability_spec.2.2.2, xbar,
    (isNash_iff rfl expReliability_spec.2.2.1 expReliability_spec.2.2.2 hxbar xbar).2
      ⟨?_, ?_⟩, 0, 1, ?_, by norm_num [G]⟩
  · rw [hsup, Fin.sum_univ_two, h1, add_zero]
  · refine Fin.forall_fin_two.2 ⟨fun _ => Fin.forall_fin_two.2 ⟨le_rfl, by norm_num [G]⟩,
      fun h => ?_⟩
    rw [h1] at h
    exact absurd h (lt_irrefl _)
  · rw [← NNReal.coe_pos, h0]; exact hlog

end Game

end Domains.Economics.Externalities.VarianTotalEffort
