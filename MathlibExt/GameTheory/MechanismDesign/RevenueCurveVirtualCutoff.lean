/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The virtual CDF of a revenue curve between the cutoff `1` and a bound `γ`

Let `r` be continuous and concave on `[0, 1]`, let `Φ` have law `virtualLaw r`, and write
`D(x) = Pr[Φ < x]` (`virtualLaw_real_Iio`; this `D` is left-continuous, so an atom of `Φ` at a
point `x` is not counted in `D(x)`). Let `q` maximize `r` on `[0, 1]`.

The landed identity `add_integral_virtualLaw_real_Ici_eq` is the case `p = 0` of Main Lemma 4 of
Jin, Lu, Qi, Tang and Xiao (arXiv:1811.00763): `r(0) + ∫_{(0, ∞)} Pr[Φ ≥ x] dx = r(q)`. This file
moves the lower cutoff from `0` to `1` under two further hypotheses on the right slope `∂₊r`:

* `virtualQuantile_eq_of_le_one`, `virtualLaw_real_Iio_eq_of_le_one`: if `∂₊r(u) ≥ 1` for
  `0 < u < q`, then `D(x) = 1 - q` for every `x ∈ (0, 1]`, including `x = 1`.
* `virtualQuantile_eq_zero`: if `∂₊r(u) ≤ γ` for `0 < u < 1`, then `D(x) = 1` for `x > γ`. Here
  `γ` is any upper bound on the right slopes; it need not be attained or be the least one.
* `integral_virtualLaw_real_Iio_eq`: if moreover `r(0) = 0`, `1 ≤ γ` and `r(q) = v q`, then `D` is
  integrable on `(1, γ]` and `∫₁^γ D = γ - 1 + q - v q`.

The number `v` enters only through the hypothesis `r(q) = v q`: for `q > 0` this says
`v = r(q)/q`, while for `q = 0` every `v` satisfies it and the identity reads `∫₁^γ D = γ - 1`.
No value law or price interpretation of `v` is assumed or derived here.

This is the computation of the integrals in Analysis II of the proof of Lemma 20 of the paper
(§5.5): there `D_k(p) = 1 - q_k` for `p ∈ (0, 1]` (equation (6)), `D_k = 1` above `γ_k`, and Main
Lemmas 1.2 (`r_k(0) = 0`) and 4 give `∫₁^{γ_k} D_k = γ_k - 1 + q_k - v_k q_k`. The paper also states
`D_k(1⁺) = 1 - q_k`; that right limit is not claimed here, since an atom of `Φ` at `1` (a piece of
`r` with slope exactly `1`) lies in `[1, ∞)` and so changes `D` just above `1`.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

variable {r : ℝ → ℝ}

/-- **Virtual quantile below the cutoff `1`.** Let `r` be concave on `[0, 1]` with maximizer `q`
there. If `∂₊r(u) ≥ 1` for `0 < u < q`, then `virtualQuantile r x = q` for every `x ∈ (0, 1]`.
In Jin, Lu, Qi, Tang and Xiao (arXiv:1811.00763, §5.5, equation (6)) this is the case of a
feasible regular buyer with monopoly quantile `q_i`: its upper-tail virtual mass at every
`p ∈ (0, 1]` is `q_i`. Only the closed endpoint `p = 1` is covered, not the right limit at `1`. -/
theorem virtualQuantile_eq_of_le_one (hr : ConcaveOn ℝ (Icc 0 1) r) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r q)
    (hC1 : ∀ u ∈ Ioo 0 q, 1 ≤ rightSlope r u) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    virtualQuantile r x = q := by
  have hsub : ∀ u ∈ insert 0 (virtualSet r x), u ≤ q := by
    rintro u (rfl | ⟨hu, hxu⟩)
    · exact hq.1
    · by_contra h
      push Not at h
      have := rightSlope_nonpos_of_gt hr hq hmax h hu.2
      linarith [hx.1]
  apply le_antisymm (csSup_le (insert_nonempty _ _) hsub)
  rcases eq_or_lt_of_le hq.1 with h0 | h0
  · rw [← h0]; exact virtualQuantile_nonneg x
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hc h0)
  refine lt_of_lt_of_le (lt_of_le_of_lt (le_max_left c 0) hu1)
    (le_csSup (bddAbove_insert_virtualSet x) (mem_insert_of_mem _ ⟨⟨?_, ?_⟩, ?_⟩))
  · exact lt_of_le_of_lt (le_max_right c 0) hu1
  · exact lt_of_lt_of_le hu2 hq.2
  · exact hx.2.trans (hC1 u ⟨lt_of_le_of_lt (le_max_right c 0) hu1, hu2⟩)

/-- **Virtual quantile above every virtual value.** If `∂₊r(u) ≤ γ` for `0 < u < 1`, then
`virtualQuantile r x = 0` for every `x > γ`. In Jin, Lu, Qi, Tang and Xiao (arXiv:1811.00763,
§5.5, Lemma 20 and Analysis II) this is `D_k(p) = 1` above the support bound `γ`; here any upper
bound on the interior right slopes suffices, and concavity is not assumed. -/
theorem virtualQuantile_eq_zero {γ x : ℝ} (htop : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope r u ≤ γ)
    (hx : γ < x) : virtualQuantile r x = 0 := by
  have : virtualSet r x = ∅ := by
    ext u
    simp only [virtualSet, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    exact fun hu => (htop u hu).trans_lt hx
  rw [virtualQuantile, this, insert_empty_eq, csSup_singleton]

/-- **The virtual CDF below the cutoff `1`.** Let `r` be concave on `[0, 1]` with maximizer `q`
there. If `∂₊r(u) ≥ 1` for `0 < u < q`, then `Pr[Φ < x] = 1 - q` for every `x ∈ (0, 1]`, where
`Φ` has law `virtualLaw r`. This is equation (6) of Jin, Lu, Qi, Tang and Xiao
(arXiv:1811.00763, §5.5), `D_i(p) = 1 - q_i` for `0 < p ≤ 1`, for a feasible regular buyer with
monopoly quantile `q_i`. The paper also writes this as the right limit `D_i(1⁺)`; that is not
claimed here, since an atom of `Φ` at `1` changes `D` just above `1`. -/
theorem virtualLaw_real_Iio_eq_of_le_one (hr : ConcaveOn ℝ (Icc 0 1) r) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r q)
    (hC1 : ∀ u ∈ Ioo 0 q, 1 ≤ rightSlope r u) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    (virtualLaw r).real (Iio x) = 1 - q := by
  rw [virtualLaw_real_Iio hr, virtualQuantile_eq_of_le_one hr hq hmax hC1 hx]

/-- **The virtual CDF integrated from `1` to `γ`.** Let `r` be continuous and concave on
`[0, 1]` with `r(0) = 0` and maximizer `q`, and let `r(q) = v q`. If `∂₊r(u) ≥ 1` for `0 < u < q`,
`1 ≤ γ` and `∂₊r(u) ≤ γ` for `0 < u < 1`, then `x ↦ Pr[Φ < x]` is integrable on `(1, γ]` and
`∫₁^γ Pr[Φ < x] dx = γ - 1 + q - v q`, where `Φ` has law `virtualLaw r`. In Analysis II of the
proof of Lemma 20 of Jin, Lu, Qi, Tang and Xiao (arXiv:1811.00763, §5.5) this is
`∫₁^{γ_k} D_k(x) dx = γ_k - 1 + q_k - v_k q_k` for a buyer with monopoly price `v_k` and
quantile `q_k` and the algorithm's cutoff `γ_k`. Here `v` need only satisfy `r(q) = v q`, so it
need not be a price when `q = 0`, and `γ` need only be an upper bound, at least `1`, on the
interior right slopes. -/
theorem integral_virtualLaw_real_Iio_eq (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0) {q v γ : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r q) (hrv : r q = v * q)
    (hC1 : ∀ u ∈ Ioo 0 q, 1 ≤ rightSlope r u) (hγ : 1 ≤ γ)
    (htop : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope r u ≤ γ) :
    IntegrableOn (fun x => (virtualLaw r).real (Iio x)) (Ioc 1 γ) ∧
      ∫ x in (1 : ℝ)..γ, (virtualLaw r).real (Iio x) = γ - 1 + q - v * q := by
  set T : ℝ → ℝ := fun x => (virtualLaw r).real (Ici x) with hT
  have hTi : IntegrableOn T (Ioi 0) := integrableOn_virtualLaw_real_Ici hr hc
  -- the cutoff-`0` identity (Main Lemma 4 at `p = 0`) with `r(0) = 0` and `r(q) = v q`
  have hML4 := add_integral_virtualLaw_real_Ici_eq hr hc hq hmax
  rw [hr0, zero_add, hrv] at hML4
  have hDT : ∀ x, (virtualLaw r).real (Iio x) = 1 - T x := fun x => by
    rw [virtualLaw_real_Iio hr]
    change 1 - virtualQuantile r x = 1 - (virtualLaw r).real (Ici x)
    rw [virtualLaw_real_Ici hr]
  -- split `(0, ∞) = (0, 1] ∪ (1, γ] ∪ (γ, ∞)`
  have hd1 : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.2 fun x hx hx' => (not_lt.2 (mem_Ioc.1 hx).2) hx'
  have hd2 : Disjoint (Ioc (1 : ℝ) γ) (Ioi γ) :=
    Set.disjoint_left.2 fun x hx hx' => (not_lt.2 (mem_Ioc.1 hx).2) hx'
  have hsplit1 : ∫ x in Ioi 0, T x = (∫ x in Ioc 0 1, T x) + ∫ x in Ioi 1, T x := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union hd1 measurableSet_Ioi
      (hTi.mono_set Ioc_subset_Ioi_self) (hTi.mono_set (Ioi_subset_Ioi zero_le_one))]
  have hsplit2 : ∫ x in Ioi 1, T x = (∫ x in Ioc 1 γ, T x) + ∫ x in Ioi γ, T x := by
    rw [← Ioc_union_Ioi_eq_Ioi hγ, setIntegral_union hd2 measurableSet_Ioi
      (hTi.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)))
      (hTi.mono_set (Ioi_subset_Ioi (zero_le_one.trans hγ)))]
  -- on `(0, 1]` the tail is `q`; above `γ` it is `0`
  have h01 : ∫ x in Ioc 0 1, T x = q := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => q) fun x hx => by
      change (virtualLaw r).real (Ici x) = q
      rw [virtualLaw_real_Ici hr, virtualQuantile_eq_of_le_one hr hq hmax hC1 hx]]
    simp
  have htail : ∫ x in Ioi γ, T x = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ)) fun x (hx : γ < x) => by
      change (virtualLaw r).real (Ici x) = 0
      rw [virtualLaw_real_Ici hr, virtualQuantile_eq_zero htop hx]]
    simp
  have hmid : ∫ x in Ioc 1 γ, T x = v * q - q := by linarith
  have hTi' : IntegrableOn T (Ioc 1 γ) :=
    hTi.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one))
  have h1i : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 1 γ) :=
    integrableOn_const (by simp [Real.volume_Ioc]) (by simp)
  have hDi : IntegrableOn (fun x => (virtualLaw r).real (Iio x)) (Ioc 1 γ) :=
    (h1i.sub hTi').congr_fun (fun x _ => (hDT x).symm) measurableSet_Ioc
  refine ⟨hDi, ?_⟩
  rw [intervalIntegral.integral_of_le hγ, setIntegral_congr_fun measurableSet_Ioc
    (fun x _ => hDT x), integral_sub h1i hTi', hmid]
  simp [Real.volume_real_Ioc_of_le hγ]
  ring

end MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
