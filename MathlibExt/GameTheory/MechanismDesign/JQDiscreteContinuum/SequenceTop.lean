/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.NextStateTop
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.Sequence

@[expose] public section

/-! # The heterogeneous sequence of SUBROUTINE states (individual support tops)

The broader state and step, separate from the frozen common-cap `SubState`/`Good`/`stepG`:
`SubStateT` carries a support top `UU i ≤ u` per buyer, and `GoodT` asks `TopState` at that top
(no `F < 1` at the common cap; strict decrease only where the buyer still sells). The step
(`nextStateT`) is built as in `Sequence` (alternative share rule `multiBuyer_selection`): the
active buyer of largest monopoly price, `∆ = min (∆*, Ψ(v))`, the selected top and shares
(`sharesOKT_exists`), the curves `innerCurveEq`, the segments `nextLam`, the tops `nextUU`
(`min U ū` for a zero share, `ū` for a positive share, which equals `v` at the equality
endpoint), the cap `ū` and `γ̄ = R⁻¹(R(γ) + ∆)`. The inner-pass premises `F < 1` and strict
decrease are supplied only for positive shares (`hF_of_share`, `hrev_of_share`).

`good_nextT`: the next state is good, `Ψ̄ = Ψ - ∆`, `R(γ̄) = R(γ) + ∆`, `∆ > 0`, and either
`∆ = ∆*` or the family shrinks. `subroutine_terminatesT`: an empty family after
`N ≤ Ψ₀/∆* + |s₀|` steps with `R(γ_N) = R(γ₀) + Ψ₀`.
-/

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw AnonymousPricingConstant
open OddsCurve (odds curveOfOdds OddsData)

/-- State of SUBROUTINE with individual support tops: active buyer set `s : Finset ℕ`, curves
`rr`, linear-odds parameters `lam`, per-buyer tops `UU : ℕ → ℝ`, common cap `u : ℝ`, and cutoff
`γ : ℝ`. -/
structure SubStateT where
  /-- the active family -/
  s : Finset ℕ
  /-- the revenue curves -/
  rr : ℕ → ℝ → ℝ
  /-- the linear-odds segments -/
  lam : ℕ → ℝ
  /-- the individual support tops -/
  UU : ℕ → ℝ
  /-- the common cap -/
  u : ℝ
  /-- the continuum threshold -/
  γ : ℝ

variable {vv : ℕ → ℝ} {δ Ds : ℝ}

/-- The total potential of the active family. -/
noncomputable def potTotalT (vv : ℕ → ℝ) (S : SubStateT) : ℝ :=
  ∑ i ∈ S.s, buyerPot (S.rr i) (vv i)

/-- Invariant for `S : SubStateT`: every `i ∈ S.s` satisfies `TopState (S.rr i) (S.lam i) (vv i)
(S.UU i)`, `S.UU i ≤ S.u`, and `0 < buyerPot (S.rr i) (vv i)`, `1 < S.γ`, and `R S.γ + ∑ i ∈
S.s, buyerPot (S.rr i) p ≤ R p - δ` on `(1, S.u]`. -/
abbrev GoodT (vv : ℕ → ℝ) (δ : ℝ) (S : SubStateT) : Prop :=
  (∀ i ∈ S.s, TopState (S.rr i) (S.lam i) (vv i) (S.UU i) ∧ S.UU i ≤ S.u) ∧
    (∀ i ∈ S.s, 0 < buyerPot (S.rr i) (vv i)) ∧ 1 < S.γ ∧
    ∀ p ∈ Ioc 1 S.u, R S.γ + ∑ i ∈ S.s, buyerPot (S.rr i) p ≤ R p - δ

/-- The step size `min Ds (∑ i ∈ S.s, buyerPot (S.rr i) (vv (topBuyer vv S.s h)))` on a nonempty
state `S : SubStateT`. -/
noncomputable def stepDeltaT (vv : ℕ → ℝ) (Ds : ℝ) (S : SubStateT) (h : S.s.Nonempty) : ℝ :=
  min Ds (∑ i ∈ S.s, buyerPot (S.rr i) (vv (topBuyer vv S.s h)))

/-- Predicate asserting that top `ub` and shares `d` satisfy the alternative-rule selection
conditions for `S : SubStateT`, top buyer `k`, and step `D`: `vv k ≤ ub ≤ S.u`, `0 ≤ d i`,
`Function.rightLim (buyerPotC (S.rr i) (vv i)) ub ≤ d i ≤ Function.leftLim (buyerPotC (S.rr i)
(vv i)) ub`, `∑ i ∈ S.s, d i = D`, `d i ≤ buyerPotC (S.rr i) (vv i) q` (`q < ub`), and
`buyerPotC (S.rr i) (vv i) p ≤ d i` (`p > ub`). -/
abbrev SharesOKT (vv : ℕ → ℝ) (S : SubStateT) (k : ℕ) (D ub : ℝ) (d : ℕ → ℝ) : Prop :=
  vv k ≤ ub ∧ ub ≤ S.u ∧
    (∀ i ∈ S.s, 0 ≤ d i ∧ Function.rightLim (buyerPotC (S.rr i) (vv i)) ub ≤ d i ∧
      d i ≤ Function.leftLim (buyerPotC (S.rr i) (vv i)) ub) ∧
    ∑ i ∈ S.s, d i = D ∧
    (∀ i ∈ S.s, ∀ q, q < ub → d i ≤ buyerPotC (S.rr i) (vv i) q) ∧
    (∀ i ∈ S.s, ∀ p, ub < p → buyerPotC (S.rr i) (vv i) p ≤ d i)

/-- For any good nonempty top-atom state `S` and `Ds > 0`, valid inner-pass shares exist. -/
theorem sharesOKT_exists {S : SubStateT} (hG : GoodT vv δ S) (hne : S.s.Nonempty)
    (hDs : 0 < Ds) :
    ∃ q : ℝ × (ℕ → ℝ), SharesOKT vv S (topBuyer vv S.s hne) (stepDeltaT vv Ds S hne) q.1 q.2 := by
  obtain ⟨hk, hvmax⟩ := topBuyer_spec vv S.s hne
  set k := topBuyer vv S.s hne
  set D := stepDeltaT vv Ds S hne with hD_def
  have hst : ∀ i ∈ S.s, TopState (S.rr i) (S.lam i) (vv i) (S.UU i) := fun i hi => (hG.1 i hi).1
  have hanti : ∀ i ∈ S.s, Antitone (buyerPotC (S.rr i) (vv i)) := fun i hi =>
    antitone_buyerPotC (antitoneOn_buyerPot (hst i hi).concave (hst i hi).cont
      (hst i hi).zero.ge (by linarith [(hst i hi).one_lt]) (hst i hi).sell_lt_one (hst i hi).max)
  have hzero : ∀ i ∈ S.s, ∀ p, S.u < p → buyerPotC (S.rr i) (vv i) p = 0 := fun i hi p hp =>
    buyerPotC_eq_zero (hst i hi).concave (hst i hi).cont (hst i hi).zero.ge
      (fun x hx => ((hst i hi).cap x hx).trans
        (mul_le_mul_of_nonneg_right (hG.1 i hi).2 hx.1)) hp
  have hDC : ∑ i ∈ S.s, buyerPotC (S.rr i) (vv i) (vv k) = ∑ i ∈ S.s, buyerPot (S.rr i) (vv k) :=
    Finset.sum_congr rfl fun i hi => by rw [buyerPotC, max_eq_left (hvmax i hi)]
  have hpos : 0 < ∑ i ∈ S.s, buyerPot (S.rr i) (vv k) :=
    (hG.2.1 k hk).trans_le (Finset.single_le_sum (f := fun i => buyerPot (S.rr i) (vv k))
      (fun i hi => buyerPot_nonneg_all _ (by linarith [(hst k hk).one_lt])) hk)
  have hD0 : 0 < D := lt_min hDs hpos
  have hDv : D ≤ ∑ i ∈ S.s, buyerPotC (S.rr i) (vv i) (vv k) := by
    rw [hDC]; exact min_le_right _ _
  obtain ⟨h1, h2, -, -, -, -, d, hd, hsum, hsel, hbey, -⟩ :=
    multiBuyer_selection S.s hanti hzero hD0
      ((hst k hk).le_top.trans (hG.1 k hk).2) hDv
  refine ⟨(_, d), h1, h2, fun i hi => ⟨?_, hd i hi⟩, hsum, hsel, hbey⟩
  set ub := selectTotal S.s (fun i => buyerPotC (S.rr i) (vv i)) D (vv k) S.u
  have h0 : 0 ≤ buyerPotC (S.rr i) (vv i) (ub + 1) :=
    buyerPot_nonneg_all _ (by linarith [(hst i hi).one_lt, le_max_right (ub + 1) (vv i)])
  exact h0.trans (((hanti i hi).le_rightLim (lt_add_one ub)).trans (hd i hi).1)

/-- The chosen cutoff `ub` (first component of `Classical.choose (sharesOKT_exists hG hne hDs)`)
for a good nonempty state `S : SubStateT` with `0 < Ds`. -/
noncomputable def nextTopT (vv : ℕ → ℝ) (Ds : ℝ) (S : SubStateT) (hG : GoodT vv δ S)
    (hne : S.s.Nonempty) (hDs : 0 < Ds) : ℝ :=
  (Classical.choose (sharesOKT_exists hG hne hDs)).1

/-- The chosen share function `d : ℕ → ℝ` (second component of `Classical.choose
(sharesOKT_exists hG hne hDs)`) for a good nonempty state `S : SubStateT` with `0 < Ds`. -/
noncomputable def nextSharesT (vv : ℕ → ℝ) (Ds : ℝ) (S : SubStateT) (hG : GoodT vv δ S)
    (hne : S.s.Nonempty) (hDs : 0 < Ds) : ℕ → ℝ :=
  (Classical.choose (sharesOKT_exists hG hne hDs)).2

/-- The chosen shares `nextSharesT` satisfy `SharesOKT` for a good nonempty top-atom state. -/
theorem nextSharesT_spec {S : SubStateT} (hG : GoodT vv δ S) (hne : S.s.Nonempty)
    (hDs : 0 < Ds) :
    SharesOKT vv S (topBuyer vv S.s hne) (stepDeltaT vv Ds S hne) (nextTopT vv Ds S hG hne hDs)
      (nextSharesT vv Ds S hG hne hDs) :=
  Classical.choose_spec (sharesOKT_exists hG hne hDs)

/-- `nextUU UU d ub i` is `min (UU i) ub` when `d i ≤ 0`, and `ub` otherwise. -/
noncomputable def nextUU (UU d : ℕ → ℝ) (ub : ℝ) (i : ℕ) : ℝ :=
  if d i ≤ 0 then min (UU i) ub else ub

/-- When `d i ≤ 0`, `nextUU UU d ub i = min (UU i) ub`. -/
theorem nextUU_of_nonpos {UU d : ℕ → ℝ} {ub : ℝ} {i : ℕ} (h : d i ≤ 0) :
    nextUU UU d ub i = min (UU i) ub := by
  simp only [nextUU, h, ↓reduceIte]

/-- When `d i > 0`, `nextUU UU d ub i = ub`. -/
theorem nextUU_of_pos {UU d : ℕ → ℝ} {ub : ℝ} {i : ℕ} (h : 0 < d i) : nextUU UU d ub i = ub := by
  simp only [nextUU, not_le.mpr h, ↓reduceIte]

/-- One SUBROUTINE transition on a good nonempty `S : SubStateT`: updates `rr` via
`innerCurveEq`, `lam` via `nextLam`, `UU` via `nextUU`, `s` to buyers with positive updated
monopoly potential, `u` to `nextTopT`, and `γ` to `Rinv (R S.γ + stepDeltaT vv Ds S hne)`. -/
noncomputable def nextStateT (vv : ℕ → ℝ) (Ds : ℝ) (S : SubStateT) (hG : GoodT vv δ S)
    (hne : S.s.Nonempty) (hDs : 0 < Ds) : SubStateT where
  s := S.s.filter fun i => 0 < buyerPot (innerCurveEq S.rr vv (nextSharesT vv Ds S hG hne hDs)
    (nextTopT vv Ds S hG hne hDs) i) (vv i)
  rr := innerCurveEq S.rr vv (nextSharesT vv Ds S hG hne hDs) (nextTopT vv Ds S hG hne hDs)
  lam := nextLam S.lam (nextSharesT vv Ds S hG hne hDs)
  UU := nextUU S.UU (nextSharesT vv Ds S hG hne hDs) (nextTopT vv Ds S hG hne hDs)
  u := nextTopT vv Ds S hG hne hDs
  γ := Rinv (R S.γ + stepDeltaT vv Ds S hne)

/-- For a good nonempty state `S` (`GoodT vv δ S`) and `0 < Ds`, `S' = nextStateT vv Ds S hG hne
hDs` satisfies `GoodT vv δ S'`, `potTotalT vv S' = potTotalT vv S - stepDeltaT vv Ds S hne`, `R
S'.γ = R S.γ + stepDeltaT vv Ds S hne`, `0 < stepDeltaT vv Ds S hne`, `S'.s.card ≤ S.s.card`,
and either `stepDeltaT vv Ds S hne = Ds` or `S'.s.card < S.s.card`. -/
theorem good_nextT {S : SubStateT} (hG : GoodT vv δ S) (hne : S.s.Nonempty) (hDs : 0 < Ds) :
    GoodT vv δ (nextStateT vv Ds S hG hne hDs) ∧
      potTotalT vv (nextStateT vv Ds S hG hne hDs) = potTotalT vv S - stepDeltaT vv Ds S hne ∧
      R (nextStateT vv Ds S hG hne hDs).γ = R S.γ + stepDeltaT vv Ds S hne ∧
      0 < stepDeltaT vv Ds S hne ∧
      (nextStateT vv Ds S hG hne hDs).s.card ≤ S.s.card ∧
      (stepDeltaT vv Ds S hne = Ds ∨ (nextStateT vv Ds S hG hne hDs).s.card < S.s.card) := by
  obtain ⟨hk, hvmax⟩ := topBuyer_spec vv S.s hne
  obtain ⟨hvk, hubu, hdb, hsum, hsel, -⟩ := nextSharesT_spec hG hne hDs
  set k := topBuyer vv S.s hne with hk_def
  set D := stepDeltaT vv Ds S hne with hD_def
  set ub := nextTopT vv Ds S hG hne hDs with hub_def
  set d := nextSharesT vv Ds S hG hne hDs with hd_def
  have hst : ∀ i ∈ S.s, TopState (S.rr i) (S.lam i) (vv i) (S.UU i) := fun i hi => (hG.1 i hi).1
  have hγ1 := hG.2.2.1
  have hvpos : ∀ i ∈ S.s, 0 < vv i := fun i hi => by linarith [(hst i hi).one_lt]
  have hvub : ∀ i ∈ S.s, vv i ≤ ub := fun i hi => (hvmax i hi).trans hvk
  -- the decrement for positive shares, with the inner-pass premises from the share
  have hdec : ∀ i ∈ S.s, 0 < d i → ∀ p ∈ Ioc 0 ub,
      buyerPot (innerCurveEq S.rr vv d ub i) p = buyerPot (S.rr i) p - d i :=
    fun i hi hdi p hp =>
      innerCurveEq_decrement (hst i hi).concave (hst i hi).cont (hst i hi).zero
        (hst i hi).one_lt (hvub i hi) (hst i hi).lam_pos (hF_of_share (hst i hi) hdi (hsel i hi))
        (hst i hi).lin (hrev_of_share (hst i hi) hdi (hsel i hi)) hdi (hsel i hi) hp
  have hkeep : ∀ i ∈ S.s, d i = 0 → innerCurveEq S.rr vv d ub i = S.rr i := fun i _ h =>
    innerCurveEq_of_nonpos h.le
  -- a buyer leaving the family is the zero buyer
  have hzero : ∀ i ∈ S.s, ¬ 0 < buyerPot (innerCurveEq S.rr vv d ub i) (vv i) →
      innerCurveEq S.rr vv d ub i = fun _ => 0 := by
    intro i hi h
    rcases eq_or_lt_of_le (hdb i hi).1 with hz | hdi
    · rw [innerCurveEq_of_nonpos hz.symm.le] at h
      exact absurd (hG.2.1 i hi) h
    · refine innerCurveEq_of_ge hdi (not_lt.1 fun hlt => h ?_)
      rw [hdec i hi hdi (vv i) ⟨hvpos i hi, hvub i hi⟩]
      linarith
  have hD0' : 0 ≤ D := le_min hDs.le (Finset.sum_nonneg fun i hi =>
    buyerPot_nonneg_all _ (by linarith [hvpos k hk]))
  have hRpos : 0 < R S.γ + D := by linarith [R_pos hγ1]
  have hR : R (Rinv (R S.γ + D)) = R S.γ + D := R_Rinv hRpos
  obtain ⟨hD0, hloss, hcard, hcase⟩ := outer_step S.s (Ψ := fun i => buyerPot (S.rr i))
    (Ψb := fun i => buyerPot (innerCurveEq S.rr vv d ub i)) (D := D) hk hG.2.1 hvpos hvmax
    (hvub k hk)
    hDs rfl (fun i hi => (hdb i hi).1) hsum hdec (fun i hi h => by simp only [hkeep i hi h])
    (fun i _ p hp => buyerPot_nonneg_all _ hp.le) (fun i _ p hp => buyerPot_nonneg_all _ hp.le)
  refine ⟨⟨fun i hi => ?_, fun i hi => (Finset.mem_filter.1 hi).2, one_lt_Rinv hRpos,
    fun p hp => ?_⟩, hloss, hR, hD0, hcard, ?_⟩
  · -- every survivor is in its top state, below the new cap `ū`
    obtain ⟨hiS, hpos⟩ := Finset.mem_filter.1 hi
    change TopState (innerCurveEq S.rr vv d ub i) (nextLam S.lam d i) (vv i)
      (nextUU S.UU d ub i) ∧ nextUU S.UU d ub i ≤ ub
    rcases eq_or_lt_of_le (hdb i hiS).1 with hz | hdi
    · rw [innerCurveEq_of_nonpos hz.symm.le, nextLam_of_nonpos hz.symm.le,
        nextUU_of_nonpos hz.symm.le]
      exact ⟨topState_zero_share (hst i hiS) (hvub i hiS) ((hdb i hiS).2.1.trans_eq hz.symm),
        min_le_right _ _⟩
    · rw [nextLam_of_pos hdi, nextUU_of_pos hdi]
      rcases lt_or_eq_of_le (hvub i hiS) with hlt | heq
      · have hF := hF_of_share (hst i hiS) hdi (hsel i hiS)
        have hrev := hrev_of_share (hst i hiS) hdi (hsel i hiS)
        rw [innerCurveEq_of_lt hdi (share_lt_pot (hst i hiS).concave (hst i hiS).cont
          (hst i hiS).zero (hst i hiS).one_lt hlt (hst i hiS).lam_pos hF (hst i hiS).lin
          hrev hdi (hsel i hiS))]
        exact ⟨topState_interior (hst i hiS) hlt hdi (hsel i hiS), le_rfl⟩
      · by_cases hge : buyerPot (S.rr i) (vv i) ≤ d i
        · exfalso
          have hpos' : 0 < buyerPot (innerCurveEq S.rr vv d ub i) (vv i) := hpos
          rw [innerCurveEq_of_ge hdi hge, buyerPot_zero_curve (hvpos i hiS)] at hpos'
          exact lt_irrefl 0 hpos'
        · rw [innerCurveEq_of_lt hdi (not_le.1 hge), ← heq]
          exact ⟨topState_top (hst i hiS) hdi (not_le.1 hge), le_rfl⟩
  · -- the slack carries to `(1, ū]`
    have h1 := outer_slack_next S.s (Ψ := fun i => buyerPot (S.rr i))
      (Ψb := fun i => buyerPot (innerCurveEq S.rr vv d ub i)) (v := vv) hR
      (fun i hi => (hdb i hi).1) hsum hdec (fun i hi h => by simp only [hkeep i hi h])
      (fun i hi h q hq => by simp only [hzero i hi h, buyerPot_zero_curve hq])
      (p := p) ⟨by linarith [hp.1], hp.2⟩
    have h2 := hG.2.2.2 p ⟨hp.1, hp.2.trans hubu⟩
    change R (Rinv (R S.γ + D)) + ∑ i ∈ S.s.filter (fun i => 0 < buyerPot
      (innerCurveEq S.rr vv d ub i) (vv i)), buyerPot (innerCurveEq S.rr vv d ub i) p ≤ R p - δ
    linarith
  · rcases hcase with h | ⟨-, -, -, h⟩
    · exact Or.inl h
    · exact Or.inr h

/-! ### The heterogeneous sequence and its termination -/

/-- Totalized transition on `{S : SubStateT // GoodT vv δ S}` given `0 < Ds`: advances via
`nextStateT` when `S.1.s.Nonempty` and leaves `S` unchanged otherwise. -/
noncomputable def stepGT (hDs : 0 < Ds) (S : {S : SubStateT // GoodT vv δ S}) :
    {S : SubStateT // GoodT vv δ S} :=
  if h : S.1.s.Nonempty then ⟨nextStateT vv Ds S.1 S.2 h hDs, (good_nextT S.2 h hDs).1⟩ else S

/-- On a nonempty good top-atom state, `stepGT` advances via `nextStateT`. -/
theorem stepGTT_of_nonempty (hDs : 0 < Ds) (S : {S : SubStateT // GoodT vv δ S})
    (h : S.1.s.Nonempty) : (stepGT hDs S).1 = nextStateT vv Ds S.1 S.2 h hDs := by
  unfold stepGT
  rw [dite_eq_left h]

/-- For any good top-atom state `S`, total remaining potential `potTotalT vv S` is nonnegative. -/
theorem potTotalT_nonneg {S : SubStateT} (hG : GoodT vv δ S) : 0 ≤ potTotalT vv S :=
  Finset.sum_nonneg fun i hi => (hG.2.1 i hi).le

/-- Positive total remaining potential implies the active buyer set `S.s` is nonempty. -/
theorem nonempty_of_potTotalT_pos {S : SubStateT} (h : 0 < potTotalT vv S) : S.s.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  simp [potTotalT, hne] at h

/-- For any good nonempty top-atom state `S`, `potTotalT vv S` is strictly positive. -/
theorem potTotalT_pos {S : SubStateT} (hG : GoodT vv δ S) (hne : S.s.Nonempty) :
    0 < potTotalT vv S := by
  obtain ⟨i, hi⟩ := hne
  exact (hG.2.1 i hi).trans_le
    (Finset.single_le_sum (f := fun i => buyerPot (S.rr i) (vv i))
      (fun j hj => (hG.2.1 j hj).le) hi)

/-- **Lemma 17 for the heterogeneous sequence** (alternative share rule, individual tops):
from any good state,
the sequence of states reaches an empty active family after `N ≤ Ψ₀/∆* + |s₀|` steps, with
`R(γ_N) = R(γ₀) + Ψ₀`. -/
theorem subroutine_terminatesT (hDs : 0 < Ds) (S0 : {S : SubStateT // GoodT vv δ S}) :
    ∃ N : ℕ, ((stepGT hDs)^[N] S0).1.s = ∅ ∧
      (∀ k < N, ((stepGT hDs)^[k] S0).1.s.Nonempty) ∧
      (N : ℝ) ≤ potTotalT vv S0.1 / Ds + S0.1.s.card ∧
      R ((stepGT hDs)^[N] S0).1.γ = R S0.1.γ + potTotalT vv S0.1 := by
  have hstep : ∀ (S : {S : SubStateT // GoodT vv δ S}) (hne : S.1.s.Nonempty),
      potTotalT vv (stepGT hDs S).1 = potTotalT vv S.1 - stepDeltaT vv Ds S.1 hne ∧
        R (stepGT hDs S).1.γ = R S.1.γ + stepDeltaT vv Ds S.1 hne ∧
        0 < stepDeltaT vv Ds S.1 hne ∧ (stepGT hDs S).1.s.card ≤ S.1.s.card ∧
        (stepDeltaT vv Ds S.1 hne = Ds ∨ (stepGT hDs S).1.s.card < S.1.s.card) := by
    intro S hne
    rw [stepGTT_of_nonempty hDs S hne]
    exact (good_nextT S.2 hne hDs).2
  obtain ⟨N, hT0, hpos, hN⟩ := exists_terminates (stepGT hDs) (fun S => potTotalT vv S.1)
    (fun S => S.1.s.card) hDs (fun S => potTotalT_nonneg S.2)
    (fun S hS => by
      obtain ⟨h1, -, h3, h4, -⟩ := hstep S (nonempty_of_potTotalT_pos hS)
      exact ⟨by linarith, h4⟩)
    (fun S hS => by
      obtain ⟨h1, -, -, -, h5⟩ := hstep S (nonempty_of_potTotalT_pos hS)
      rcases h5 with h | h
      · left; rw [h1, h]
      · exact Or.inr h)
    S0
  refine ⟨N, ?_, fun k hk => nonempty_of_potTotalT_pos (hpos k hk), hN, ?_⟩
  · by_contra hne
    have := potTotalT_pos ((stepGT hDs)^[N] S0).2 (Finset.nonempty_iff_ne_empty.2 hne)
    linarith
  · have h := R_output_eq (γ := fun k => ((stepGT hDs)^[k] S0).1.γ)
      (Ψ := fun k => potTotalT vv ((stepGT hDs)^[k] S0).1) (N := N)
      (fun k hk => by
        simp only [Function.iterate_succ_apply']
        obtain ⟨h1, h2, -⟩ := hstep _ (nonempty_of_potTotalT_pos (hpos k hk))
        rw [h1, h2]
        ring)
      hT0
    simpa using h

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
