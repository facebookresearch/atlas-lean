/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SterileInsectRelease
import MathlibExt.Analysis.ODE.LyapunovStability
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Initial enclosures for the sterile insect release observer

The two sterile populations have the same input. Their difference decays exactly, and
this controls the sign of the correction in the fertile-male equation. Before the first
contact of any wild population with its upper estimate, each gap has a scalar exponential
lower bound. The aquatic bound uses the maximum of the true female population on the
finite time interval, not a uniform estimate on the observer.

This proves the strict initial enclosure case of the interval-observer problem in
`SterileInsectReleaseWanted`, including a possibly exact initial sterile estimate. The
feedback conclusion uses the release inequality of
`IsClampedSolution.convergesExp_of_observerFeedback`.
-/

public section

open Real Set

namespace Domains.Biology.Epidemiology.SterileInsectRelease

variable {p : Params} {u E M F Ms EU MU FU MsL : ℝ → ℝ} {ωM : ℝ}

/-- For a clamped solution and an observer driven by the true total male count with
any gain, the sterile estimation error decays at rate `δs`. The lower estimate stays
above its free-decay trajectory even for a time-varying nonnegative release. -/
theorem observer_gap_bounds (h : IsClampedSolution p u E M F Ms)
    (ho : IsObserver p ωM u (fun t => M t + Ms t) EU MU FU MsL) {t : ℝ} (ht : 0 ≤ t) :
    Ms t - MsL t = exp (-p.δs * t) * (Ms 0 - MsL 0) ∧
    exp (-p.δs * t) * MsL 0 ≤ MsL t := by
  have d (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt (fun x => Ms x - MsL x) (-p.δs * (Ms s - MsL s)) (Ici 0) s := by
    refine (((h s hs).2.2.2.2.1).fun_sub (ho s hs).2.2.2).congr_deriv ?_
    unfold sterileField
    ring
  have upper := le_exp_mul_of_hasDerivWithinAt_Ici (a := p.δs)
    (u := fun s => Ms s - MsL s) (u' := fun s => -p.δs * (Ms s - MsL s))
    d (fun _ _ => le_rfl) ht
  have lower := le_exp_mul_of_hasDerivWithinAt_Ici (a := p.δs)
    (u := fun s => -(Ms s - MsL s)) (u' := fun s => -(-p.δs * (Ms s - MsL s)))
    (fun s hs => (d s hs).neg) (fun s _ => by linarith) ht
  have free := le_exp_mul_of_hasDerivWithinAt_Ici (a := p.δs)
    (u := fun s => -MsL s) (u' := fun s => -sterileField p (u s) (MsL s))
    (fun s hs => (ho s hs).2.2.2.neg) (fun s hs => by
      simp only [sterileField]
      linarith [(h s hs).1]) ht
  exact ⟨le_antisymm upper (by linarith), by linarith⟩

-- No continuity of the mating fraction at the empty male population is needed.
private theorem fraction_order (p : Params) {m s v w : ℝ} (hm : 0 ≤ m) (hmv : m < v)
    (hw : 0 ≤ w) (hws : w ≤ s) : matingFraction p m s ≤ matingFraction p v w := by
  have hv := hm.trans_lt hmv
  have hvw := add_pos_of_pos_of_nonneg hv (mul_nonneg p.γ_pos.le hw)
  unfold matingFraction
  rcases hm.eq_or_lt with h0 | hp
  · rw [← h0, zero_div]
    exact div_nonneg hv.le hvw.le
  have hms := add_pos_of_pos_of_nonneg hp (mul_nonneg p.γ_pos.le (hw.trans hws))
  rw [div_le_div_iff₀ hms hvw]
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul hmv.le hws hw hv.le) p.γ_pos.le]

private theorem aquatic_gap (p : Params) {e f v w B : ℝ} (he : e ≤ v) (hf : f ≤ w)
    (hf0 : 0 ≤ f) (hb : f ≤ B) :
    clampedAquaticField p e f - clampedAquaticField p v w ≤
      -(p.νE + p.δE + p.βE * B / p.K) * (e - v) := by
  have hd := div_nonneg (sub_nonneg.mpr he) p.K_pos.le
  have hmax : max (1 - e / p.K) 0 ≤ max (1 - v / p.K) 0 + (v - e) / p.K := by
    refine max_le ?_ (add_nonneg (le_max_right _ _) hd)
    rw [sub_div]
    linarith [le_max_left (1 - v / p.K) 0]
  have aux : f * max (1 - e / p.K) 0 ≤ w * max (1 - v / p.K) 0 + B * ((v - e) / p.K) := by
    refine (mul_le_mul_of_nonneg_left hmax hf0).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hf (le_max_right _ _))
      (mul_le_mul_of_nonneg_right hb hd)
  unfold clampedAquaticField
  simp only [div_eq_mul_inv] at aux ⊢
  linarith [mul_le_mul_of_nonneg_left aux p.βE_pos.le]

-- Bound one signed error up to and including a possible first contact. Only the
-- half-open interval needs the differential inequality.
private theorem no_contact {x y dx dy : ℝ → ℝ} {T k : ℝ} (hT : 0 ≤ T)
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (dx t) (Ici 0) t)
    (hy : ∀ t, 0 ≤ t → HasDerivWithinAt y (dy t) (Ici 0) t)
    (h0 : x 0 < y 0) (hb : ∀ t ∈ Ico 0 T, dx t - dy t ≤ -k * (x t - y t)) :
    x T < y T := by
  have d := fun t ht => (hx t ht).fun_sub (hy t ht)
  have g := le_gronwallBound_of_liminf_deriv_right_le (f := fun t => x t - y t)
    (f' := fun t => dx t - dy t) (δ := x 0 - y 0) (K := -k) (ε := 0) (a := 0) (b := T)
    (fun t ht => (d t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun t ht _ hr => ((d t ht.1).mono (Ici_subset_Ici.2 ht.1)).liminf_right_slope_le hr)
    le_rfl (fun t ht => by simpa using hb t ht) T ⟨hT, le_rfl⟩
  rw [gronwallBound_ε0] at g
  exact sub_lt_zero.mp (g.trans_lt (mul_neg_of_neg_of_pos (sub_lt_zero.mpr h0) (exp_pos _)))

/-- For a clamped solution and an observer driven by the true total male count with
nonnegative gain, initially strict upper estimates on the aquatic, fertile-male and female
populations stay strict. The sterile estimate stays between zero and the true sterile
population if it starts in this closed interval. No later observer signs are assumed. -/
theorem observer_strict_order (h : IsClampedSolution p u E M F Ms)
    (ho : IsObserver p ωM u (fun t => M t + Ms t) EU MU FU MsL) (hg : 0 ≤ ωM)
    (he : E 0 < EU 0) (hm : M 0 < MU 0) (hf : F 0 < FU 0)
    (hs : MsL 0 ≤ Ms 0) (hl : 0 ≤ MsL 0) {T : ℝ} (hT : 0 ≤ T) :
    E T < EU T ∧ M T < MU T ∧ F T < FU T ∧ MsL T ≤ Ms T ∧ 0 ≤ MsL T := by
  have sterile (t : ℝ) (ht : 0 ≤ t) : MsL t ≤ Ms t ∧ 0 ≤ MsL t := by
    obtain ⟨err, free⟩ := observer_gap_bounds h ho ht
    exact ⟨sub_nonneg.mp (err.symm ▸ mul_nonneg (exp_pos _).le (sub_nonneg.mpr hs)),
      (mul_nonneg (exp_pos _).le hl).trans free⟩
  let worst := fun t => max (E t - EU t) (max (M t - MU t) (F t - FU t))
  have hw : ContinuousOn worst (Icc 0 T) := by
    have ce : ContinuousOn (fun t => E t - EU t) (Ici 0) := fun t ht =>
      ((h t ht).2.1.fun_sub (ho t ht).1).continuousWithinAt
    have cm : ContinuousOn (fun t => M t - MU t) (Ici 0) := fun t ht =>
      ((h t ht).2.2.1.fun_sub (ho t ht).2.1).continuousWithinAt
    have cf : ContinuousOn (fun t => F t - FU t) (Ici 0) := fun t ht =>
      ((h t ht).2.2.2.1.fun_sub (ho t ht).2.2.1).continuousWithinAt
    exact (ce.sup (cm.sup cf)).mono Icc_subset_Ici_self
  have order (t : ℝ) : worst t < 0 ↔ E t < EU t ∧ M t < MU t ∧ F t < FU t := by
    simp only [worst, max_lt_iff, sub_lt_zero]
  suffices hwT : worst T < 0 by
    obtain ⟨e, m, f⟩ := (order T).mp hwT
    exact ⟨e, m, f, sterile T hT⟩
  by_contra! bad
  have compact : IsCompact {t | t ∈ Icc 0 T ∧ 0 ≤ worst t} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le continuousOn_const hw)
      (fun _ ht => ht.1)
  obtain ⟨b, ⟨⟨hb, hbt⟩, hbad⟩, hfirst⟩ := compact.exists_isLeast ⟨T, ⟨hT, le_rfl⟩, bad⟩
  have before (s : ℝ) (hsb : s ∈ Ico 0 b) : E s < EU s ∧ M s < MU s ∧ F s < FU s :=
    (order s).mp (lt_of_not_ge fun hn =>
      hsb.2.not_ge (hfirst ⟨⟨hsb.1, hsb.2.le.trans hbt⟩, hn⟩))
  have contF : ContinuousOn F (Icc 0 T) := fun t ht =>
    (h t ht.1).2.2.2.1.continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image contF
  apply hbad.not_gt
  rw [order]
  refine ⟨?_, ?_, ?_⟩
  · refine no_contact (k := p.νE + p.δE + p.βE * B / p.K) hb
      (dx := fun t => clampedAquaticField p (E t) (F t))
      (dy := fun t => clampedAquaticField p (EU t) (FU t))
      (fun t ht => (h t ht).2.1) (fun t ht => (ho t ht).1) he fun t ht => ?_
    obtain ⟨e, -, f⟩ := before t ht
    exact aquatic_gap p e.le f.le (h t ht.1).2.2.2.2.2.2.2.1
      (hB ⟨t, ⟨ht.1, ht.2.le.trans hbt⟩, rfl⟩)
  · refine no_contact (k := p.δM + ωM) hb (dx := fun t => maleField p (E t) (M t))
      (dy := fun t => observerMaleField p ωM (M t + Ms t) (EU t) (MU t) (MsL t))
      (fun t ht => (h t ht).2.2.1) (fun t ht => (ho t ht).2.1) hm fun t ht => ?_
    have c := mul_nonneg (sub_nonneg.mpr p.ν_lt_one.le) p.νE_pos.le
    unfold observerMaleField maleField
    linarith [mul_le_mul_of_nonneg_left (before t ht).1.le c,
      mul_le_mul_of_nonneg_left (sterile t ht.1).1 hg]
  · refine no_contact (k := p.δF) hb
      (dx := fun t => controlledFemaleField p (E t) (M t) (F t) (Ms t))
      (dy := fun t => controlledFemaleField p (EU t) (MU t) (FU t) (MsL t))
      (fun t ht => (h t ht).2.2.2.1) (fun t ht => (ho t ht).2.2.1) hf fun t ht => ?_
    obtain ⟨e, m, -⟩ := before t ht
    obtain ⟨s, l⟩ := sterile t ht.1
    obtain ⟨-, -, -, -, -, e0, m0, -, s0⟩ := h t ht.1
    have r := fraction_order p m0 m l s
    have r0 : 0 ≤ matingFraction p (M t) (Ms t) :=
      div_nonneg m0 (add_nonneg m0 (mul_nonneg p.γ_pos.le s0))
    have k := mul_nonneg p.ν_pos.le p.νE_pos.le
    have comp := mul_le_mul (mul_le_mul_of_nonneg_left e.le k) r r0
      (mul_nonneg k (e0.trans e.le))
    unfold controlledFemaleField
    linarith

/-- For a clamped solution, use the observer driven by the true total male count with
nonnegative gain. Suppose the three wild estimates start strictly above the populations
and the sterile estimate starts between zero and the true sterile count. If `α` exceeds
`(offspringNumber p - 1) / γ`, `ω > 0` and the release rate satisfies the observer feedback
inequality at every nonnegative time, the wild populations decay exponentially. -/
theorem convergesExp_of_initial_enclosure (h : IsClampedSolution p u E M F Ms)
    (ho : IsObserver p ωM u (fun t => M t + Ms t) EU MU FU MsL) (hg : 0 ≤ ωM)
    (he : E 0 < EU 0) (hm : M 0 < MU 0) (hf : F 0 < FU 0)
    (hs : MsL 0 ≤ Ms 0) (hl : 0 ≤ MsL 0) {α ω : ℝ}
    (hα : (offspringNumber p - 1) / p.γ < α) (hω : 0 < ω)
    (hu : ∀ t, 0 ≤ t →
      α * max (observerMaleField p ωM (M t + Ms t) (EU t) (MU t) (MsL t)) 0 +
        ω * α * MU t + (p.δs - ω) * MsL t ≤ u t) :
    ConvergesExp E M F := by
  refine h.convergesExp_of_observerFeedback ho hα hω hu (fun t ht => ?_) hl
  obtain ⟨-, m, -, s, -⟩ := observer_strict_order h ho hg he hm hf hs hl ht
  exact ⟨m.le, s⟩

end Domains.Biology.Epidemiology.SterileInsectRelease
