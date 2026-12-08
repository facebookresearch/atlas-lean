/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.SequenceTop
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.DilatedSegment
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.Preprocessing
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.Dilation

@[expose] public section

/-! # From the preprocessed instance to the heterogeneous SUBROUTINE (§5.2)

The preprocessed buyer is `r* = dilateCurve r (1 + ε) u* a` with `u* = R⁻¹(ε)` and cutoff
`a = virtualQuantile r (1 + ε)` (Fact 6.2 and the tail chord). This file connects it to the
heterogeneous state `GoodT` (individual tops; here every top is the cap `u*`, which `TopState`
allows since it asks nothing above the buyer's support):

* `topState_dilate`: the `TopState` of `r*`, with monopoly price `segV` and segment `segK`, from
  the checked lemmas of `PreprocessChord`/`DilatedSegment`; the premises are `0 < a < 1` and the
  **strict chord** `c a < r(a)`, which gives `r*(a) > a`, hence `r*(a) > 0` and `segV > 1`;
* `buyerPot_dilate_le`, `ineq31_curves`: inequality (31) in curve form,
  `Σᵢ Ψ(p, r*ᵢ) ≤ R((1 + ε) p)` on `(1, u*]`, from the original constraint (C2) in curve form
  `Σᵢ Ψ(x, rᵢ) ≤ R(x)` (`x > 1`) and `Pr[valueᵢ ≥ x] < 1` for `x > 1` (finite potentials);
* `prep_goodT`: the initial heterogeneous state is good, with `γ* = R⁻¹(δ*)`;
* `prep_terminatesT`: the constructed sequence (alternative share rule) reaches an empty active
  family with `R(γ̂) = R(γ*) + Ψ₀`.

The active family `s ⊆ t` consists of the buyers with `0 < a < 1` and the strict chord. Open
(not assumed elsewhere, not proved here): that dropping the other buyers loses nothing in the
objective (for `a = 0` the dilated buyer has virtual CDF `1` on `(0, ∞)`), and the threshold atom
`c a = r(a)`, which a generic `ε` should avoid.
-/

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw AnonymousPricingConstant
open OddsCurve (odds curveOfOdds OddsData)

variable {r : ℝ → ℝ} {c u : ℝ}

/-- The strict chord at the cutoff gives `r*(a) > a`. -/
theorem lt_dilateCurve_cutoff (hc : 0 < c) (hr : ConcaveOn ℝ (Icc 0 1) r) (hr1 : 0 ≤ r 1)
    (hu1 : 1 < u) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hstrict : c * a < r a) :
    a < dilateCurve r c u a a := by
  rw [dilateCurve_eq_capCurve hc hr hr1 (by linarith) ha1 ha0.le le_rfl]
  unfold capCurve
  refine lt_min ((lt_div_iff₀ hc).2 (by linarith)) (by nlinarith)

/-- For `c > 0`, `r` concave and continuous on `[0, 1]` with `r(0) ≥ 0`, `r(1) ≥ 0`, `u > 1`, `a
= virtualQuantile r c ∈ (0, 1)`, and strict chord `c * a < r a`, the dilated curve satisfies
`TopState (dilateCurve r c u a) (segK r c u) (segV r c u) u`. -/
theorem topState_dilate (hc : 0 < c) (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hcr : ContinuousOn r (Icc 0 1)) (hr0 : 0 ≤ r 0) (hr1 : 0 ≤ r 1) (hu1 : 1 < u)
    (ha0 : 0 < virtualQuantile r c) (ha1 : virtualQuantile r c < 1)
    (hstrict : c * virtualQuantile r c < r (virtualQuantile r c)) :
    TopState (dilateCurve r c u (virtualQuantile r c)) (segK r c u) (segV r c u) u := by
  have hu : 1 ≤ u := hu1.le
  have hval := lt_dilateCurve_cutoff (u := u) hc hr hr1 hu1 ha0 ha1 hstrict
  have hpos : 0 < dilateCurve r c u (virtualQuantile r c) (virtualQuantile r c) := ha0.trans hval
  have hv1 : 1 < segV r c u := by
    unfold segV
    rw [one_lt_div ha0]
    exact hval
  have hconc := concaveOn_dilateCurve (u := u) (a := virtualQuantile r c) hc hr
  have hcont := continuousOn_dilateCurve (c := c) (u := u) (a := virtualQuantile r c) hcr
  have hzero : dilateCurve r c u (virtualQuantile r c) 0 = 0 :=
    dilateCurve_zero hc hr hr0 hr1 (by linarith) ha0.le ha1
  have hcut : sellQuantile (dilateCurve r c u (virtualQuantile r c)) (segV r c u) =
      virtualQuantile r c :=
    sellQuantile_dilateCurve_cutoff hc hr hr1 hu ha0 ha1 hpos
  refine ⟨hconc, hcont, hzero, hv1, ?_, ?_, fun p hp => ?_, fun p hp hs => ?_,
    fun x hx => ?_, fun w hw => ?_, fun x _ => dilateCurve_le_cap⟩
  · unfold segV
    rw [div_le_iff₀ ha0]
    exact dilateCurve_le_cap
  · unfold segK
    exact div_pos hpos (by linarith)
  · exact odds_dilateCurve_segment hc hr hcr hr0 hr1 hu ha0 ha1 hpos hp
  · exact dilateCurve_strict_monopoly hc hr hcr hr0 hr1 hu ha0 ha1 hpos hp.1 hs
  · rw [hcut]
    exact dilateCurve_le_cutoff hc hr hcr hr0 hr1 hu ha1 hx
  · rw [hcut] at hw
    exact one_le_rightSlope_dilateCurve hc hr hcr hr1 hu ha1 hw

/-! ### Inequality (31) in curve form -/

/-- Dilation lowers the potential: `Ψ(p, r*) ≤ Ψ((1 + ε) p, r)`. -/
theorem buyerPot_dilate_le {ε a p : ℝ} (hε : 0 ≤ ε) (hp : 0 ≤ p)
    (hcr : ContinuousOn r (Icc 0 1)) (hdil0 : 0 ≤ dilateCurve r (1 + ε) u a 0)
    (hs1 : sellQuantile r ((1 + ε) * p) < 1) :
    buyerPot (dilateCurve r (1 + ε) u a) p ≤ buyerPot r ((1 + ε) * p) := by
  have hc : (0 : ℝ) < 1 + ε := by linarith
  have hle := sellQuantile_le_of_mul_le hc hdil0
    (fun q _ => mul_dilateCurve_le (r := r) (u := u) (a := a) hc) p
  have hs0 : 0 ≤ sellQuantile (dilateCurve r (1 + ε) u a) p :=
    (sellQuantile_mem (continuousOn_dilateCurve hcr) hdil0 p).1.1
  unfold buyerPot
  exact pricingPotential_le_dilate hε hp (by linarith) (by linarith) (by linarith)

/-- `prepCurve r ε` is `dilateCurve r (1 + ε) (Rinv ε) (virtualQuantile r (1 + ε))`. -/
noncomputable def prepCurve (r : ℝ → ℝ) (ε : ℝ) : ℝ → ℝ :=
  dilateCurve r (1 + ε) (Rinv ε) (virtualQuantile r (1 + ε))

/-- `prepPot s rr ε p` is `∑ i ∈ s, buyerPot (prepCurve (rr i) ε) p`. -/
noncomputable def prepPot (s : Finset ℕ) (rr : ℕ → ℝ → ℝ) (ε : ℝ) (p : ℝ) : ℝ :=
  ∑ i ∈ s, buyerPot (prepCurve (rr i) ε) p

/-- For `s ⊆ t`, `ε > 0`, curves `rr i` continuous on `[0, 1]` (`i ∈ s`) with `0 ≤ prepCurve (rr
i) ε 0`, `sellQuantile (rr i) x < 1` for `x > 1`, and `∑ i ∈ t, buyerPot (rr i) x ≤ R x` for `x
> 1`, every `p ∈ (1, Rinv ε]` satisfies `prepPot s rr ε p ≤ R ((1 + ε) * p)`. -/
theorem ineq31_curves {t s : Finset ℕ} (hst : s ⊆ t) {rr : ℕ → ℝ → ℝ} {ε : ℝ} (hε0 : 0 < ε)
    (hcr : ∀ i ∈ s, ContinuousOn (rr i) (Icc 0 1)) (hdil0 : ∀ i ∈ s, 0 ≤ prepCurve (rr i) ε 0)
    (hs1 : ∀ i ∈ s, ∀ x, 1 < x → sellQuantile (rr i) x < 1)
    (hC2 : ∀ x, 1 < x → ∑ i ∈ t, buyerPot (rr i) x ≤ R x) :
    ∀ p ∈ Ioc 1 (Rinv ε), prepPot s rr ε p ≤ R ((1 + ε) * p) := by
  intro p hp
  have hcp : 1 < (1 + ε) * p := by nlinarith [hp.1]
  calc prepPot s rr ε p ≤ ∑ i ∈ s, buyerPot (rr i) ((1 + ε) * p) :=
        Finset.sum_le_sum fun i hi =>
          buyerPot_dilate_le hε0.le (by linarith [hp.1]) (hcr i hi) (hdil0 i hi) (hs1 i hi _ hcp)
    _ ≤ ∑ i ∈ t, buyerPot (rr i) ((1 + ε) * p) :=
        Finset.sum_le_sum_of_subset_of_nonneg hst fun i _ _ =>
          buyerPot_nonneg_all _ (by linarith)
    _ ≤ R ((1 + ε) * p) := hC2 _ hcp

/-! ### The initial heterogeneous state and the run -/

/-- Initial `SubStateT` for active family `s`, setting curves `prepCurve (rr i) ε`, segments
`segK (rr i) (1 + ε) (Rinv ε)`, individual tops and common cap `Rinv ε`, and cutoff `Rinv
(slackParam ε (prepPot s rr ε))`. -/
noncomputable def prepStateT (s : Finset ℕ) (rr : ℕ → ℝ → ℝ) (ε : ℝ) : SubStateT where
  s := s
  rr := fun i => prepCurve (rr i) ε
  lam := fun i => segK (rr i) (1 + ε) (Rinv ε)
  UU := fun _ => Rinv ε
  u := Rinv ε
  γ := Rinv (slackParam ε (prepPot s rr ε))

/-- For `s ⊆ t`, `0 < ε < 1`, curves `rr i` (`i ∈ s`) concave and continuous on `[0, 1]` with
`rr i 0 ≥ 0`, `rr i 1 ≥ 0`, `sellQuantile (rr i) x < 1` (`x > 1`), `∑ i ∈ t, buyerPot (rr i) x ≤
R x` (`x > 1`), and `0 < virtualQuantile (rr i) (1 + ε) < 1` with strict chord `(1 + ε) * a < rr
i a`, `prepStateT s rr ε` satisfies `GoodT (fun i => segV (rr i) (1 + ε) (Rinv ε)) (slackParam ε
(prepPot s rr ε))`. -/
theorem prep_goodT {t s : Finset ℕ} (hst : s ⊆ t) {rr : ℕ → ℝ → ℝ} {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (hr : ∀ i ∈ s, ConcaveOn ℝ (Icc 0 1) (rr i))
    (hcr : ∀ i ∈ s, ContinuousOn (rr i) (Icc 0 1)) (hr0 : ∀ i ∈ s, 0 ≤ rr i 0)
    (hr1 : ∀ i ∈ s, 0 ≤ rr i 1) (hs1 : ∀ i ∈ s, ∀ x, 1 < x → sellQuantile (rr i) x < 1)
    (hC2 : ∀ x, 1 < x → ∑ i ∈ t, buyerPot (rr i) x ≤ R x)
    (ha0 : ∀ i ∈ s, 0 < virtualQuantile (rr i) (1 + ε))
    (ha1 : ∀ i ∈ s, virtualQuantile (rr i) (1 + ε) < 1)
    (hstrict : ∀ i ∈ s,
      (1 + ε) * virtualQuantile (rr i) (1 + ε) < rr i (virtualQuantile (rr i) (1 + ε))) :
    GoodT (fun i => segV (rr i) (1 + ε) (Rinv ε)) (slackParam ε (prepPot s rr ε))
      (prepStateT s rr ε) := by
  have hc : (0 : ℝ) < 1 + ε := by linarith
  have hu1 : 1 < Rinv ε := one_lt_Rinv hε0
  have hst' : ∀ i ∈ s, TopState (prepCurve (rr i) ε) (segK (rr i) (1 + ε) (Rinv ε))
      (segV (rr i) (1 + ε) (Rinv ε)) (Rinv ε) := fun i hi =>
    topState_dilate hc (hr i hi) (hcr i hi) (hr0 i hi) (hr1 i hi) hu1 (ha0 i hi) (ha1 i hi)
      (hstrict i hi)
  have h31 := ineq31_curves hst hε0 hcr (fun i hi => (hst' i hi).zero.ge) hs1 hC2
  have hδ0 : 0 < slackParam ε (prepPot s rr ε) :=
    lt_of_lt_of_le (by positivity) (slackParam_ge hε0 hε1 h31)
  refine ⟨fun i hi => ⟨hst' i hi, le_rfl⟩, fun i hi => ?_, one_lt_Rinv hδ0,
    fun p hp => hybrid_slack hε0 hε1 h31 hp⟩
  have h := hst' i hi
  change 0 < buyerPot (prepCurve (rr i) ε) (segV (rr i) (1 + ε) (Rinv ε))
  rw [buyerPot_eq_log_of_odds h.concave h.cont h.zero.ge (by linarith [h.one_lt]) h.lam_pos
    (h.lin _ ⟨by linarith [h.one_lt], le_rfl⟩)]
  exact Real.log_pos (by linarith [h.lam_pos])

/-- For `s ⊆ t`, `0 < ε < 1`, `0 < Ds`, curves `rr i` (`i ∈ s`) concave and continuous on `[0,
1]` with `rr i 0 ≥ 0`, `rr i 1 ≥ 0`, `sellQuantile (rr i) x < 1` (`x > 1`), `∑ i ∈ t, buyerPot
(rr i) x ≤ R x` (`x > 1`), and `0 < virtualQuantile (rr i) (1 + ε) < 1` with `(1 + ε) *
virtualQuantile (rr i) (1 + ε) < rr i (virtualQuantile (rr i) (1 + ε))`, iterating `stepGT hDs`
from `prepStateT s rr ε` reaches an empty active set `((stepGT hDs)^[N] ...).1.s = ∅` in
finitely many steps `N` with `(N : ℝ) ≤ potTotalT _ (prepStateT s rr ε) / Ds + s.card` and `R
((stepGT hDs)^[N] ...).1.γ = R (prepStateT s rr ε).γ + potTotalT _ (prepStateT s rr ε)`. -/
theorem prep_terminatesT {t s : Finset ℕ} (hst : s ⊆ t) {rr : ℕ → ℝ → ℝ} {ε Ds : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hr : ∀ i ∈ s, ConcaveOn ℝ (Icc 0 1) (rr i))
    (hcr : ∀ i ∈ s, ContinuousOn (rr i) (Icc 0 1)) (hr0 : ∀ i ∈ s, 0 ≤ rr i 0)
    (hr1 : ∀ i ∈ s, 0 ≤ rr i 1) (hs1 : ∀ i ∈ s, ∀ x, 1 < x → sellQuantile (rr i) x < 1)
    (hC2 : ∀ x, 1 < x → ∑ i ∈ t, buyerPot (rr i) x ≤ R x)
    (ha0 : ∀ i ∈ s, 0 < virtualQuantile (rr i) (1 + ε))
    (ha1 : ∀ i ∈ s, virtualQuantile (rr i) (1 + ε) < 1)
    (hstrict : ∀ i ∈ s,
      (1 + ε) * virtualQuantile (rr i) (1 + ε) < rr i (virtualQuantile (rr i) (1 + ε)))
    (hDs : 0 < Ds) :
    ∃ N : ℕ,
      ((stepGT (vv := fun i => segV (rr i) (1 + ε) (Rinv ε))
        (δ := slackParam ε (prepPot s rr ε)) hDs)^[N]
          ⟨prepStateT s rr ε, prep_goodT hst hε0 hε1 hr hcr hr0 hr1 hs1 hC2 ha0 ha1
            hstrict⟩).1.s = ∅ ∧
      R ((stepGT (vv := fun i => segV (rr i) (1 + ε) (Rinv ε))
        (δ := slackParam ε (prepPot s rr ε)) hDs)^[N]
          ⟨prepStateT s rr ε, prep_goodT hst hε0 hε1 hr hcr hr0 hr1 hs1 hC2 ha0 ha1
            hstrict⟩).1.γ =
        R (Rinv (slackParam ε (prepPot s rr ε))) +
          potTotalT (fun i => segV (rr i) (1 + ε) (Rinv ε)) (prepStateT s rr ε) := by
  obtain ⟨N, h1, -, -, h4⟩ := subroutine_terminatesT hDs
    ⟨prepStateT s rr ε, prep_goodT hst hε0 hε1 hr hcr hr0 hr1 hs1 hC2 ha0 ha1 hstrict⟩
  exact ⟨N, h1, h4⟩

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
