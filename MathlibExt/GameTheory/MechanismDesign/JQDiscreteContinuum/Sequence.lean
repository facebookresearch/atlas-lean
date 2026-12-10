/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.NextState

@[expose] public section

/-! # The finite sequence of curve states of SUBROUTINE (alternative share rule)

A state is an active family `s` of buyers with curves `rr i`, segments `lam i`, a support cap `u`
and a continuum threshold `γ`; the monopoly prices `vv i` stay fixed (Lemma 16.2). `Good` is the
invariant: every active buyer is in `BuyerState` at cap `u` and has positive potential at
`vv i`, `γ > 1`, and the slack (33) holds on `(1, u]`.

One step from a good state with a nonempty active family (`nextState`), all data constructed:

* the active buyer `k` with the largest monopoly price (`topBuyer`, from
  `Finset.exists_max_image`);
* `∆ = min (∆*, Ψ(v_k))` (`stepDelta`);
* the selected top `ū` and the shares, chosen from `shares_exist` (the **alternative share rule**
  `multiBuyer_selection`, not the paper's DIMINISH order);
* the new curves `innerCurveEq` (kept, DIMINISHed or the zero buyer), the new segments
  (`nextLam`), the cap `ū`, the threshold `γ̄ = R⁻¹(R(γ) + ∆)`;
* the new active family: the buyers with positive potential at `vv i` (retired buyers are
  dropped; the indices stay the original ones, so no renumbering is needed).

`good_next` proves the next state is good, with the exact accounting `Ψ̄ = Ψ - ∆`,
`R(γ̄) = R(γ) + ∆`, `∆ > 0`, and either `∆ = ∆*` or the active family shrinks. `stepG` is the
step on good states (the identity on an empty family), and `subroutine_terminates` gives
`N ≤ Ψ₀/∆* + |s₀|` with an empty active family and `R(γ_N) = R(γ₀) + Ψ₀`.

Not covered here: objective monotonicity across a step and the quantile inequalities (6)/(7)
(the objective owner's), and the initial good state (preprocessing).
-/

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw AnonymousPricingConstant
open OddsCurve (odds curveOfOdds OddsData)

/-- State of SUBROUTINE under a common cap: active buyer set `s : Finset ℕ`, curves `rr`,
linear-odds parameters `lam`, common price cap `u : ℝ`, and continuum cutoff `γ : ℝ`. -/
structure SubState where
  /-- the active family -/
  s : Finset ℕ
  /-- the revenue curves -/
  rr : ℕ → ℝ → ℝ
  /-- the linear-odds segments `odds = p / lam` below the monopoly price -/
  lam : ℕ → ℝ
  /-- the support cap -/
  u : ℝ
  /-- the continuum threshold -/
  γ : ℝ

variable {vv : ℕ → ℝ} {δ Ds : ℝ}

/-- The total potential of the active family. -/
noncomputable def potTotal (vv : ℕ → ℝ) (S : SubState) : ℝ :=
  ∑ i ∈ S.s, buyerPot (S.rr i) (vv i)

/-- Invariant for a common-cap state `S : SubState`: every `i ∈ S.s` satisfies `BuyerState (S.rr
i) (S.lam i) (vv i) S.u` and `0 < buyerPot (S.rr i) (vv i)`, `1 < S.γ`, and `R S.γ + ∑ i ∈ S.s,
buyerPot (S.rr i) p ≤ R p - δ` for every `p ∈ (1, S.u]`. -/
abbrev Good (vv : ℕ → ℝ) (δ : ℝ) (S : SubState) : Prop :=
  (∀ i ∈ S.s, BuyerState (S.rr i) (S.lam i) (vv i) S.u) ∧
    (∀ i ∈ S.s, 0 < buyerPot (S.rr i) (vv i)) ∧ 1 < S.γ ∧
    ∀ p ∈ Ioc 1 S.u, R S.γ + ∑ i ∈ S.s, buyerPot (S.rr i) p ≤ R p - δ

/-- The active buyer with the largest monopoly price. -/
noncomputable def topBuyer (vv : ℕ → ℝ) (s : Finset ℕ) (h : s.Nonempty) : ℕ :=
  Classical.choose (Finset.exists_max_image s vv h)

/-- For a nonempty finite set `s` and `vv : ℕ → ℝ`, `topBuyer vv s h ∈ s` and `vv i ≤ vv
(topBuyer vv s h)` for every `i ∈ s`. -/
theorem topBuyer_spec (vv : ℕ → ℝ) (s : Finset ℕ) (h : s.Nonempty) :
    topBuyer vv s h ∈ s ∧ ∀ i ∈ s, vv i ≤ vv (topBuyer vv s h) :=
  Classical.choose_spec (Finset.exists_max_image s vv h)

/-- The step size `min Ds (∑ i ∈ S.s, buyerPot (S.rr i) (vv (topBuyer vv S.s h)))` on a nonempty
state `S : SubState`. -/
noncomputable def stepDelta (vv : ℕ → ℝ) (Ds : ℝ) (S : SubState) (h : S.s.Nonempty) : ℝ :=
  min Ds (∑ i ∈ S.s, buyerPot (S.rr i) (vv (topBuyer vv S.s h)))

/-- Predicate asserting that top `ub` and shares `d` satisfy the alternative-rule selection
conditions for state `S`, top buyer `k`, and step `D`: `vv k ≤ ub ≤ S.u`, `0 ≤ d i`,
`Function.rightLim (buyerPotC (S.rr i) (vv i)) ub ≤ d i ≤ Function.leftLim (buyerPotC (S.rr i)
(vv i)) ub`, `∑ i ∈ S.s, d i = D`, `d i ≤ buyerPotC (S.rr i) (vv i) q` (`q < ub`), and
`buyerPotC (S.rr i) (vv i) p ≤ d i` (`p > ub`). -/
abbrev SharesOK (vv : ℕ → ℝ) (S : SubState) (k : ℕ) (D ub : ℝ) (d : ℕ → ℝ) : Prop :=
  vv k ≤ ub ∧ ub ≤ S.u ∧
    (∀ i ∈ S.s, 0 ≤ d i ∧ Function.rightLim (buyerPotC (S.rr i) (vv i)) ub ≤ d i ∧
      d i ≤ Function.leftLim (buyerPotC (S.rr i) (vv i)) ub) ∧
    ∑ i ∈ S.s, d i = D ∧
    (∀ i ∈ S.s, ∀ q, q < ub → d i ≤ buyerPotC (S.rr i) (vv i) q) ∧
    (∀ i ∈ S.s, ∀ p, ub < p → buyerPotC (S.rr i) (vv i) p ≤ d i)

/-- For any good nonempty state `S` and `Ds > 0`, valid inner-pass shares exist. -/
theorem sharesOK_exists {S : SubState} (hG : Good vv δ S) (hne : S.s.Nonempty) (hDs : 0 < Ds) :
    ∃ q : ℝ × (ℕ → ℝ), SharesOK vv S (topBuyer vv S.s hne) (stepDelta vv Ds S hne) q.1 q.2 := by
  obtain ⟨hk, hvmax⟩ := topBuyer_spec vv S.s hne
  have hDC : ∑ i ∈ S.s, buyerPotC (S.rr i) (vv i) (vv (topBuyer vv S.s hne)) =
      ∑ i ∈ S.s, buyerPot (S.rr i) (vv (topBuyer vv S.s hne)) :=
    Finset.sum_congr rfl fun i hi => by rw [buyerPotC, max_eq_left (hvmax i hi)]
  obtain ⟨ub, d, h⟩ := shares_exist hG.1 hk hvmax (hG.2.1 _ hk) hDs
    (D := stepDelta vv Ds S hne) (by unfold stepDelta; rw [hDC])
  exact ⟨(ub, d), h⟩

/-- The chosen cutoff `ub` (first component of `Classical.choose (sharesOK_exists hG hne hDs)`)
for a good nonempty state `S : SubState` with `0 < Ds`. -/
noncomputable def nextTop (vv : ℕ → ℝ) (Ds : ℝ) (S : SubState) (hG : Good vv δ S)
    (hne : S.s.Nonempty) (hDs : 0 < Ds) : ℝ :=
  (Classical.choose (sharesOK_exists hG hne hDs)).1

/-- The chosen share function `d : ℕ → ℝ` (second component of `Classical.choose
(sharesOK_exists hG hne hDs)`) for a good nonempty state `S : SubState` with `0 < Ds`. -/
noncomputable def nextShares (vv : ℕ → ℝ) (Ds : ℝ) (S : SubState) (hG : Good vv δ S)
    (hne : S.s.Nonempty) (hDs : 0 < Ds) : ℕ → ℝ :=
  (Classical.choose (sharesOK_exists hG hne hDs)).2

/-- The chosen shares `nextShares` satisfy `SharesOK` for a good nonempty state. -/
theorem nextShares_spec {S : SubState} (hG : Good vv δ S) (hne : S.s.Nonempty) (hDs : 0 < Ds) :
    SharesOK vv S (topBuyer vv S.s hne) (stepDelta vv Ds S hne) (nextTop vv Ds S hG hne hDs)
      (nextShares vv Ds S hG hne hDs) :=
  Classical.choose_spec (sharesOK_exists hG hne hDs)

/-- `nextLam lam d i` is `lam i` when `d i ≤ 0`, and `Real.exp (-d i) * lam i - (1 - Real.exp
(-d i))` otherwise. -/
noncomputable def nextLam (lam d : ℕ → ℝ) (i : ℕ) : ℝ :=
  if d i ≤ 0 then lam i else Real.exp (-d i) * lam i - (1 - Real.exp (-d i))

/-- When `d i ≤ 0`, `nextLam lam d i = lam i`. -/
theorem nextLam_of_nonpos {lam d : ℕ → ℝ} {i : ℕ} (h : d i ≤ 0) : nextLam lam d i = lam i := by
  simp only [nextLam, h, ↓reduceIte]

/-- When `d i > 0`, `nextLam lam d i = Real.exp (-d i) * lam i - (1 - Real.exp (-d i))`. -/
theorem nextLam_of_pos {lam d : ℕ → ℝ} {i : ℕ} (h : 0 < d i) :
    nextLam lam d i = Real.exp (-d i) * lam i - (1 - Real.exp (-d i)) := by
  simp only [nextLam, not_le.mpr h, ↓reduceIte]

/-- One SUBROUTINE transition on a good nonempty common-cap state `S`: replaces `rr` by
`innerCurveEq`, `lam` by `nextLam`, `s` by buyers with positive updated monopoly potential, `u`
by `nextTop`, and `γ` by `Rinv (R S.γ + stepDelta vv Ds S hne)`. -/
noncomputable def nextState (vv : ℕ → ℝ) (Ds : ℝ) (S : SubState) (hG : Good vv δ S)
    (hne : S.s.Nonempty) (hDs : 0 < Ds) : SubState where
  s := S.s.filter fun i => 0 < buyerPot (innerCurveEq S.rr vv (nextShares vv Ds S hG hne hDs)
    (nextTop vv Ds S hG hne hDs) i) (vv i)
  rr := innerCurveEq S.rr vv (nextShares vv Ds S hG hne hDs) (nextTop vv Ds S hG hne hDs)
  lam := nextLam S.lam (nextShares vv Ds S hG hne hDs)
  u := nextTop vv Ds S hG hne hDs
  γ := Rinv (R S.γ + stepDelta vv Ds S hne)

/-- For a good nonempty state `S` (`Good vv δ S`) and `0 < Ds`, `S' = nextState vv Ds S hG hne
hDs` satisfies `Good vv δ S'`, `potTotal vv S' = potTotal vv S - stepDelta vv Ds S hne`, `R S'.γ
= R S.γ + stepDelta vv Ds S hne`, `0 < stepDelta vv Ds S hne`, `S'.s.card ≤ S.s.card`, and
either `stepDelta vv Ds S hne = Ds` or `S'.s.card < S.s.card`. -/
theorem good_next {S : SubState} (hG : Good vv δ S) (hne : S.s.Nonempty) (hDs : 0 < Ds) :
    Good vv δ (nextState vv Ds S hG hne hDs) ∧
      potTotal vv (nextState vv Ds S hG hne hDs) = potTotal vv S - stepDelta vv Ds S hne ∧
      R (nextState vv Ds S hG hne hDs).γ = R S.γ + stepDelta vv Ds S hne ∧
      0 < stepDelta vv Ds S hne ∧
      (nextState vv Ds S hG hne hDs).s.card ≤ S.s.card ∧
      (stepDelta vv Ds S hne = Ds ∨ (nextState vv Ds S hG hne hDs).s.card < S.s.card) := by
  obtain ⟨hk, hvmax⟩ := topBuyer_spec vv S.s hne
  obtain ⟨hvk, hubu, hdb, hsum, hsel, -⟩ := nextShares_spec hG hne hDs
  set k := topBuyer vv S.s hne with hk_def
  set D := stepDelta vv Ds S hne with hD_def
  set ub := nextTop vv Ds S hG hne hDs with hub_def
  set d := nextShares vv Ds S hG hne hDs with hd_def
  have hst := hG.1
  have hγ1 := hG.2.2.1
  have hvub : ∀ i ∈ S.s, vv i ≤ ub := fun i hi => (hvmax i hi).trans hvk
  have hF : ∀ i ∈ S.s, ∀ p ∈ Ioo 0 ub, (valueLaw (S.rr i)).real (Iio p) < 1 := fun i hi p hp =>
    (hst i hi).lt_one p ⟨hp.1, hp.2.trans_le hubu⟩
  have hrev : ∀ i ∈ S.s, ∀ p ∈ Ioo (vv i) ub,
      p / (1 + odds (S.rr i) p) < vv i / (1 + vv i / S.lam i) := fun i hi p hp =>
    (hst i hi).rev p ⟨hp.1, hp.2.trans_le hubu⟩
  have hD0' : 0 ≤ D := le_min hDs.le (Finset.sum_nonneg fun i hi =>
    buyerPot_nonneg_all _ (by linarith [(hst k hk).one_lt]))
  have hRpos : 0 < R S.γ + D := by linarith [R_pos hγ1]
  have hR : R (Rinv (R S.γ + D)) = R S.γ + D := R_Rinv hRpos
  obtain ⟨⟨hD0, hloss, hcard, hcase⟩, -, hslackid⟩ :=
    outer_step_curves (s := S.s) (rr := S.rr) (vv := vv) (d := d) (lam := S.lam) (k := k)
      (ub := ub) (D := D) (Ds := Ds) (γ := S.γ) (γ' := Rinv (R S.γ + D)) hk
      (fun i hi => (hst i hi).concave) (fun i hi => (hst i hi).cont) (fun i hi => (hst i hi).zero)
      (fun i hi => (hst i hi).one_lt) hvub (fun i hi => (hst i hi).lam_pos) hF
      (fun i hi => (hst i hi).lin) hrev hG.2.1 hvmax hDs rfl (fun i hi => (hdb i hi).1) hsum
      (fun i hi _ => hsel i hi) hR
  refine ⟨⟨fun i hi => ?_, fun i hi => (Finset.mem_filter.1 hi).2, one_lt_Rinv hRpos,
    fun p hp => ?_⟩, hloss, hR, hD0, hcard, ?_⟩
  · -- every survivor is again in the buyer state, at cap `ū`
    obtain ⟨hiS, hpos⟩ := Finset.mem_filter.1 hi
    change BuyerState (innerCurveEq S.rr vv d ub i) (nextLam S.lam d i) (vv i) ub
    rcases eq_or_lt_of_le (hdb i hiS).1 with hz | hdi
    · rw [innerCurveEq_of_nonpos hz.symm.le, nextLam_of_nonpos hz.symm.le]
      exact state_zero_share (hst i hiS) (hvub i hiS) hubu ((hdb i hiS).2.1.trans_eq hz.symm)
    · rw [nextLam_of_pos hdi]
      rcases lt_or_eq_of_le (hvub i hiS) with hlt | heq
      · rw [innerCurveEq_of_lt hdi (share_lt_pot (hst i hiS).concave (hst i hiS).cont
          (hst i hiS).zero (hst i hiS).one_lt hlt (hst i hiS).lam_pos (hF i hiS) (hst i hiS).lin
          (hrev i hiS) hdi (hsel i hiS))]
        exact state_interior (hst i hiS) hlt hubu hdi (hsel i hiS)
      · by_cases hge : buyerPot (S.rr i) (vv i) ≤ d i
        · exfalso
          have hpos' : 0 < buyerPot (innerCurveEq S.rr vv d ub i) (vv i) := hpos
          rw [innerCurveEq_of_ge hdi hge,
            buyerPot_zero_curve (by linarith [(hst i hiS).one_lt])] at hpos'
          exact lt_irrefl 0 hpos'
        · rw [innerCurveEq_of_lt hdi (not_le.1 hge), ← heq]
          exact state_top (hst i hiS) hdi (not_le.1 hge)
  · -- the slack carries to `(1, ū]`
    have h1 := hslackid p ⟨by linarith [hp.1], hp.2⟩
    have h2 := hG.2.2.2 p ⟨hp.1, hp.2.trans hubu⟩
    change R (Rinv (R S.γ + D)) + ∑ i ∈ S.s.filter (fun i => 0 < buyerPot
      (innerCurveEq S.rr vv d ub i) (vv i)), buyerPot (innerCurveEq S.rr vv d ub i) p ≤ R p - δ
    linarith
  · rcases hcase with h | ⟨-, -, -, h⟩
    · exact Or.inl h
    · exact Or.inr h

/-! ### The sequence of states and its termination -/

/-- Totalized transition on `{S : SubState // Good vv δ S}` given `0 < Ds`: advances via
`nextState` when `S.1.s.Nonempty` and leaves `S` unchanged when `S.1.s = ∅`. -/
noncomputable def stepG (hDs : 0 < Ds) (S : {S : SubState // Good vv δ S}) :
    {S : SubState // Good vv δ S} :=
  if h : S.1.s.Nonempty then ⟨nextState vv Ds S.1 S.2 h hDs, (good_next S.2 h hDs).1⟩ else S

/-- On a nonempty good state, `stepG` advances via `nextState`. -/
theorem stepG_of_nonempty (hDs : 0 < Ds) (S : {S : SubState // Good vv δ S})
    (h : S.1.s.Nonempty) : (stepG hDs S).1 = nextState vv Ds S.1 S.2 h hDs := by
  unfold stepG
  rw [dite_eq_left h]

/-- For any good state `S`, total remaining potential `potTotal vv S` is nonnegative. -/
theorem potTotal_nonneg {S : SubState} (hG : Good vv δ S) : 0 ≤ potTotal vv S :=
  Finset.sum_nonneg fun i hi => (hG.2.1 i hi).le

/-- Positive total remaining potential implies the active buyer set `S.s` is nonempty. -/
theorem nonempty_of_potTotal_pos {S : SubState} (h : 0 < potTotal vv S) : S.s.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  simp [potTotal, hne] at h

/-- For any good nonempty state `S`, `potTotal vv S` is strictly positive. -/
theorem potTotal_pos {S : SubState} (hG : Good vv δ S) (hne : S.s.Nonempty) :
    0 < potTotal vv S := by
  obtain ⟨i, hi⟩ := hne
  exact (hG.2.1 i hi).trans_le
    (Finset.single_le_sum (f := fun i => buyerPot (S.rr i) (vv i))
      (fun j hj => (hG.2.1 j hj).le) hi)

/-- **Lemma 17 for the constructed sequence** (alternative share rule): from any good state,
the sequence of states reaches an empty active family after `N ≤ Ψ₀/∆* + |s₀|` steps, with
`R(γ_N) = R(γ₀) + Ψ₀`. -/
theorem subroutine_terminates (hDs : 0 < Ds) (S0 : {S : SubState // Good vv δ S}) :
    ∃ N : ℕ, ((stepG hDs)^[N] S0).1.s = ∅ ∧
      (∀ k < N, ((stepG hDs)^[k] S0).1.s.Nonempty) ∧
      (N : ℝ) ≤ potTotal vv S0.1 / Ds + S0.1.s.card ∧
      R ((stepG hDs)^[N] S0).1.γ = R S0.1.γ + potTotal vv S0.1 := by
  have hstep : ∀ (S : {S : SubState // Good vv δ S}) (hne : S.1.s.Nonempty),
      potTotal vv (stepG hDs S).1 = potTotal vv S.1 - stepDelta vv Ds S.1 hne ∧
        R (stepG hDs S).1.γ = R S.1.γ + stepDelta vv Ds S.1 hne ∧
        0 < stepDelta vv Ds S.1 hne ∧ (stepG hDs S).1.s.card ≤ S.1.s.card ∧
        (stepDelta vv Ds S.1 hne = Ds ∨ (stepG hDs S).1.s.card < S.1.s.card) := by
    intro S hne
    rw [stepG_of_nonempty hDs S hne]
    exact (good_next S.2 hne hDs).2
  obtain ⟨N, hT0, hpos, hN⟩ := exists_terminates (stepG hDs) (fun S => potTotal vv S.1)
    (fun S => S.1.s.card) hDs (fun S => potTotal_nonneg S.2)
    (fun S hS => by
      obtain ⟨h1, -, h3, h4, -⟩ := hstep S (nonempty_of_potTotal_pos hS)
      exact ⟨by linarith, h4⟩)
    (fun S hS => by
      obtain ⟨h1, -, -, -, h5⟩ := hstep S (nonempty_of_potTotal_pos hS)
      rcases h5 with h | h
      · left; rw [h1, h]
      · exact Or.inr h)
    S0
  refine ⟨N, ?_, fun k hk => nonempty_of_potTotal_pos (hpos k hk), hN, ?_⟩
  · by_contra hne
    have := potTotal_pos ((stepG hDs)^[N] S0).2 (Finset.nonempty_iff_ne_empty.2 hne)
    linarith
  · have h := R_output_eq (γ := fun k => ((stepG hDs)^[k] S0).1.γ)
      (Ψ := fun k => potTotal vv ((stepG hDs)^[k] S0).1) (N := N)
      (fun k hk => by
        simp only [Function.iterate_succ_apply']
        obtain ⟨h1, h2, -⟩ := hstep _ (nonempty_of_potTotal_pos (hpos k hk))
        rw [h1, h2]
        ring)
      hT0
    simpa using h

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
