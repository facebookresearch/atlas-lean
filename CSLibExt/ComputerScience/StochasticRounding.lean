/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.FloatingPoint
public import CSLibExt.Algorithms.Lean.Numerical.StochasticRoundingError
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic


/-!
# Proportional stochastic rounding

The proportional law, threshold rounding and independent uniform seeds, with floating-point
error bounds, the subnormal counterexample and the midpoint criterion.

Source: M. P. Connolly, N. J. Higham and T. Mary, *Stochastic rounding and its probabilistic
backward error analysis*, SIAM J. Sci. Comput. 43(1):A566–A585 (2021), §1, (1.1)–(1.2)
(proportional mode 2), and §2, (2.4a)–(2.4b),
https://eprints.maths.manchester.ac.uk/2763/1/paper.pdf.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.FloatingPoint.StochasticRounding

open MeasureTheory ProbabilityTheory

/-- The greatest representable value below an input and the least one above it. -/
def IsRoundingPair (F : Set ℝ) (x lower upper : ℝ) : Prop :=
  IsGreatest (F ∩ Set.Iic x) lower ∧ IsLeast (F ∩ Set.Ici x) upper

/-- The proportional upward probability, clipped to the unit interval outside valid pairs. -/
noncomputable def probabilityUp (x lower upper : ℝ) : ↥(Set.Icc (0 : ℝ) 1) :=
  ⟨max 0 (min 1 ((x - lower) / (upper - lower))),
    le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Return `upper` if `sample < probabilityUp x lower upper`, and `lower` otherwise. -/
noncomputable def round (x lower upper sample : ℝ) : ℝ :=
  if sample < (probabilityUp x lower upper : ℝ) then upper else lower

/-- The two-point law of proportional stochastic rounding, including coincident endpoints. -/
noncomputable def law (x lower upper : ℝ) : Measure ℝ :=
  bernoulliMeasure upper lower (probabilityUp x lower upper)

/-- Independent uniform samples, one coordinate for each operation of a finite computation. -/
noncomputable def seeds (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc (0 : ℝ) 1))

private theorem probabilityUp_eq (F : Set ℝ) (x lower upper : ℝ)
    (h : IsRoundingPair F x lower upper) :
    (probabilityUp x lower upper : ℝ) = (x - lower) / (upper - lower) := by
  have hl : lower ≤ x := h.1.1.2
  have hu : x ≤ upper := h.2.1.2
  have h0 : 0 ≤ (x - lower) / (upper - lower) :=
    div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (hl.trans hu))
  have h1 : (x - lower) / (upper - lower) ≤ 1 := by
    rcases (hl.trans hu).eq_or_lt with he | he
    · simp [he]
    · exact (div_le_one (sub_pos.mpr he)).mpr (by linarith)
  simp only [probabilityUp, min_eq_right h1, max_eq_right h0]

private theorem uniform_probability :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  constructor
  simp

private theorem seeds_spec (n : ℕ) : IsProbabilityMeasure (seeds n) ∧
    iIndepFun (fun (i : Fin n) (ω : Fin n → ℝ) => ω i) (seeds n) ∧
    ∀ i : Fin n, (seeds n).map (fun ω => ω i) =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
  let _ := uniform_probability
  refine ⟨by unfold seeds; infer_instance, ?_, ?_⟩
  · exact iIndepFun_pi (μ := fun _ : Fin n => volume.restrict (Set.Icc (0 : ℝ) 1))
      (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  · intro i
    simpa [seeds] using Measure.pi_map_eval
      (fun _ : Fin n => volume.restrict (Set.Icc (0 : ℝ) 1)) i

private theorem uniform_threshold (p : ↥(Set.Icc (0 : ℝ) 1)) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Iio (p : ℝ)) = p := by
  rw [measureReal_restrict_apply measurableSet_Iio]
  have hs : Set.Iio (p : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 (p : ℝ) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨hzp, hz0, _⟩
      exact ⟨hz0, hzp⟩
    · rintro ⟨hz0, hzp⟩
      exact ⟨hzp, hz0, hzp.le.trans p.property.2⟩
  rw [hs, measureReal_def, Real.volume_Ico]
  simp [p.property.1]

private theorem round_map (x lower upper : ℝ) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (round x lower upper) =
      law x lower upper := by
  classical
  let _ := uniform_probability
  let p := probabilityUp x lower upper
  let f : ℝ → ℝ := (Set.Iio (p : ℝ)).indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator measurableSet_Iio
  have hp := hasLaw_indicator_one_bernoulliMeasure (M := ℝ)
    (P := volume.restrict (Set.Icc (0 : ℝ) 1)) (s := Set.Iio (p : ℝ))
    measurableSet_Iio.nullMeasurableSet
  have hp' : (volume.restrict (Set.Icc (0 : ℝ) 1)).map f =
      bernoulliMeasure (1 : ℝ) 0 p := by
    convert hp.map_eq using 1
    exact congrArg (bernoulliMeasure (1 : ℝ) 0) (Subtype.ext (uniform_threshold p).symm)
  let g : ℝ → ℝ := fun z => lower + (upper - lower) * z
  have hg : Measurable g := by fun_prop
  have hcomp : g ∘ f = round x lower upper := by
    funext z
    simp only [Function.comp_apply, f, g, round, Set.indicator_apply, Set.mem_Iio, p]
    split_ifs <;> ring
  rw [← hcomp, ← Measure.map_map hg hf, hp', map_bernoulliMeasure]
  simp [g, law, p]

private theorem law_spec (F : Set ℝ) (x lower upper : ℝ)
    (h : IsRoundingPair F x lower upper) :
    (probabilityUp x lower upper : ℝ) = (x - lower) / (upper - lower) ∧
    IsProbabilityMeasure (law x lower upper) ∧
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (round x lower upper) =
      law x lower upper ∧
    (∀ᵐ r ∂law x lower upper, r ∈ F ∧ (r = lower ∨ r = upper)) ∧
    (x ∉ F →
      (law x lower upper).real {upper} = (x - lower) / (upper - lower) ∧
      (law x lower upper).real {lower} = 1 - (x - lower) / (upper - lower)) ∧
    (x ∈ F → law x lower upper = Measure.dirac x) ∧
    (∫ r, r ∂law x lower upper) = x := by
  classical
  have hp := probabilityUp_eq F x lower upper h
  have hl : lower ≤ x := h.1.1.2
  have hu : x ≤ upper := h.2.1.2
  have hdirac : x ∈ F → law x lower upper = Measure.dirac x := by
    intro hx
    have he₁ : lower = x := le_antisymm hl (h.1.2 ⟨hx, le_rfl⟩)
    have he₂ : upper = x := le_antisymm (h.2.2 ⟨hx, le_rfl⟩) hu
    rw [law, he₁, he₂, bernoulliMeasure_self_eq_dirac]
  refine ⟨hp, by unfold law; infer_instance, round_map x lower upper, ?_, ?_, hdirac, ?_⟩
  · rw [law, bernoulliMeasure_def, ae_add_measure_iff]
    constructor
    · apply Measure.ae_smul_measure
      simp only [ae_dirac_eq, Filter.eventually_pure]
      exact ⟨h.2.1.1, Or.inr trivial⟩
    · apply Measure.ae_smul_measure
      simp only [ae_dirac_eq, Filter.eventually_pure]
      exact ⟨h.1.1.1, Or.inl trivial⟩
  · intro hx
    have hne : lower ≠ upper := by
      intro he
      apply hx
      have hex : x = lower := le_antisymm (by simpa [he] using hu) hl
      simpa [hex] using h.1.1.1
    constructor
    · simpa [law, hp] using bernoulliMeasure_real_apply_of_mem_of_notMem
        (probabilityUp x lower upper) (measurableSet_singleton upper)
        (Set.mem_singleton upper) (by simpa using hne)
    · simpa [law, hp] using bernoulliMeasure_real_apply_of_notMem_of_mem
        (probabilityUp x lower upper) (measurableSet_singleton lower)
        (by simpa using hne.symm) (Set.mem_singleton lower)
  · by_cases he : lower = upper
    · have hx : x = lower := le_antisymm (by simpa [he] using hu) hl
      rw [law, he, bernoulliMeasure_self_eq_dirac, integral_dirac]
      exact he.symm.trans hx.symm
    · rw [law, integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul, hp]
      field_simp
      ring

private theorem pair_of_nearest (F : Set ℝ)
    (hn : ∀ y : ℝ, ∃ r ∈ F, ∀ s ∈ F, |r - y| ≤ |s - y|)
    (x a b : ℝ) (ha : a ∈ F) (hb : b ∈ F) (hax : a ≤ x) (hxb : x ≤ b) :
    ∃ lower upper : ℝ, IsRoundingPair F x lower upper ∧ a ≤ lower ∧ upper ≤ b := by
  let S := F ∩ Set.Iic x
  let T := F ∩ Set.Ici x
  have hS : S.Nonempty := ⟨a, ha, hax⟩
  have hT : T.Nonempty := ⟨b, hb, hxb⟩
  have hSA : BddAbove S := ⟨x, fun _ h => h.2⟩
  have hTB : BddBelow T := ⟨x, fun _ h => h.2⟩
  have hlx : sSup S ≤ x := csSup_le hS (fun _ h => h.2)
  have hxu : x ≤ sInf T := le_csInf hT (fun _ h => h.2)
  have hlF : sSup S ∈ F := by
    obtain ⟨r, hr, hn'⟩ := hn (sSup S)
    have he : |r - sSup S| = 0 := by
      apply le_antisymm _ (abs_nonneg _)
      have hs : sSup S ≤ sSup S - |r - sSup S| := by
        apply csSup_le hS
        intro s hs
        have hsle := le_csSup hSA hs
        have hd := hn' s hs.1
        rw [abs_of_nonpos (show s - sSup S ≤ 0 by linarith)] at hd
        linarith
      linarith
    have he' : r = sSup S := sub_eq_zero.mp (abs_eq_zero.mp he)
    simpa [← he'] using hr
  have huF : sInf T ∈ F := by
    obtain ⟨r, hr, hn'⟩ := hn (sInf T)
    have he : |r - sInf T| = 0 := by
      apply le_antisymm _ (abs_nonneg _)
      have hs : sInf T + |r - sInf T| ≤ sInf T := by
        apply le_csInf hT
        intro s hs
        have hsle := csInf_le hTB hs
        have hd := hn' s hs.1
        rw [abs_of_nonneg (show 0 ≤ s - sInf T by linarith)] at hd
        linarith
      linarith
    have he' : r = sInf T := sub_eq_zero.mp (abs_eq_zero.mp he)
    simpa [← he'] using hr
  exact ⟨sSup S, sInf T,
    ⟨⟨⟨hlF, hlx⟩, fun _ h => le_csSup hSA h⟩,
      ⟨⟨huF, hxu⟩, fun _ h => csInf_le hTB h⟩⟩,
    le_csSup hSA ⟨ha, hax⟩, csInf_le hTB ⟨hb, hxb⟩⟩

private theorem relative_endpoint (x r B : ℝ) (hx : x ≠ 0)
    (h : |r - x| ≤ B * |x|) : ∃ δ : ℝ, r = x * (1 + δ) ∧ |δ| ≤ B := by
  refine ⟨(r - x) / x, ?_, ?_⟩
  · field_simp
    ring
  · rw [abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hx)).mpr h

/-- A rounding pair gives main's `Neighbors` with the same endpoints. -/
private def toNeighbors {F : Set ℝ} {x lower upper : ℝ} (h : IsRoundingPair F x lower upper) :
    _root_.Cslib.Algorithms.Lean.Numerical.StochasticRounding.Neighbors F x :=
  ⟨lower, upper, h.1, h.2⟩

private theorem endpoints_of_abs {x lower upper B : ℝ} (hB : 0 ≤ B)
    (hl : |lower - x| ≤ B * |x|) (hu : |upper - x| ≤ B * |x|) :
    ∀ r : ℝ, r = lower ∨ r = upper → ∃ δ : ℝ, r = x * (1 + δ) ∧ |δ| ≤ B := by
  intro r hr
  have hr' : |r - x| ≤ B * |x| := by rcases hr with rfl | rfl <;> assumption
  by_cases hx : x = 0
  · subst hx
    have : r = 0 := by simpa using hr'
    exact ⟨0, by simp [this], by simpa using hB⟩
  · exact relative_endpoint x r B hx hr'

private theorem unbounded_spec (t : ℕ) (ht : 1 ≤ t) (x : ℝ) :
    (∃ δ : ℝ, fl t x = x * (1 + δ) ∧ |δ| ≤ (2 : ℝ) ^ (-(t : ℤ))) ∧
    ∃ lower upper : ℝ,
    IsRoundingPair {r : ℝ | IsFloat t r} x lower upper ∧
    ∀ r : ℝ, r = lower ∨ r = upper →
      ∃ δ : ℝ, r = x * (1 + δ) ∧ |δ| ≤ 2 * (2 : ℝ) ^ (-(t : ℤ)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨δ, hδ, hfl⟩ := exists_fl_eq_mul_one_add (p := t) x
    exact ⟨δ, hfl, hδ⟩
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |x| (by norm_num : (1 : ℝ) < 2)
    have h1 : |(1 : ℤ)| < 2 ^ t := by
      have h2 : (2 : ℤ) ≤ 2 ^ t := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) ht
      rw [abs_one]
      omega
    have hb : IsFloat t ((2 : ℝ) ^ n) := ⟨1, n, h1, by simp⟩
    have ha : IsFloat t (-(2 : ℝ) ^ n) := ⟨-1, n, by simpa using h1, by simp⟩
    obtain ⟨lower, upper, hpair, -, -⟩ := pair_of_nearest {r : ℝ | IsFloat t r}
      (fun z => ⟨fl t z, isFloat_fl ht z,
        fun _ hs => abs_fl_sub_le_of_isFloat ht z hs⟩)
      x _ _ ha hb (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])
    obtain ⟨hl, hu⟩ :=
      _root_.Cslib.Algorithms.Lean.Numerical.StochasticRounding.abs_sub_le ht (toNeighbors hpair)
    exact ⟨lower, upper, hpair, endpoints_of_abs (by positivity) hl hu⟩

private theorem bounded_finite (t : ℕ) (qmin qmax : ℤ) :
    Set.Finite {r : ℝ | IsFloatIn t qmin qmax r} := by
  have hfin : Set.Finite ((Set.Icc (-(2 : ℤ) ^ t) ((2 : ℤ) ^ t)) ×ˢ
      Set.Icc qmin qmax) := (Set.finite_Icc (-(2 : ℤ) ^ t) ((2 : ℤ) ^ t)).prod
        (Set.finite_Icc qmin qmax)
  apply (hfin.image (fun z : ℤ × ℤ => (z.1 : ℝ) * 2 ^ z.2)).subset
  rintro r ⟨m, e, hm, he₁, he₂, rfl⟩
  refine ⟨(m, e), ⟨?_, ⟨he₁, he₂⟩⟩, rfl⟩
  exact abs_le.mp hm.le

private theorem bounded_spec (t : ℕ) (ht : 1 ≤ t) (qmin qmax : ℤ) (hq : qmin ≤ qmax)
    (x : ℝ) (hlo : (2 : ℝ) ^ (qmin + ((t : ℤ) - 1)) ≤ |x|)
    (hhi : |x| ≤ ((2 : ℝ) ^ t - 1) * (2 : ℝ) ^ qmax) :
    ∃ lower upper : ℝ,
      IsRoundingPair {r : ℝ | IsFloatIn t qmin qmax r} x lower upper ∧
      ∀ r : ℝ, r = lower ∨ r = upper →
        ∃ δ : ℝ, r = x * (1 + δ) ∧ |δ| ≤ 2 * (2 : ℝ) ^ (-(t : ℤ)) := by
  let F := {r : ℝ | IsFloatIn t qmin qmax r}
  have h1 : (1 : ℤ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have hm : |(2 : ℤ) ^ t - 1| < 2 ^ t := by
    rw [abs_of_nonneg (by omega)]
    omega
  have hb : IsFloatIn t qmin qmax (((2 : ℝ) ^ t - 1) * (2 : ℝ) ^ qmax) :=
    ⟨2 ^ t - 1, qmax, hm, hq, le_rfl, by push_cast; ring⟩
  have ha : IsFloatIn t qmin qmax (-(((2 : ℝ) ^ t - 1) * (2 : ℝ) ^ qmax)) :=
    ⟨-(2 ^ t - 1), qmax, by rwa [abs_neg], hq, le_rfl, by push_cast; ring⟩
  have hfin : F.Finite := bounded_finite t qmin qmax
  have hS : (F ∩ Set.Iic x).Nonempty :=
    ⟨-(((2 : ℝ) ^ t - 1) * (2 : ℝ) ^ qmax), ha, show _ ≤ x by linarith [neg_abs_le x]⟩
  have hT : (F ∩ Set.Ici x).Nonempty :=
    ⟨((2 : ℝ) ^ t - 1) * (2 : ℝ) ^ qmax, hb, show x ≤ _ by linarith [le_abs_self x]⟩
  have hpair : IsRoundingPair F x (sSup (F ∩ Set.Iic x)) (sInf (F ∩ Set.Ici x)) :=
    ⟨hS.isGreatest_csSup (hfin.inter_of_left _), hT.isLeast_csInf (hfin.inter_of_left _)⟩
  obtain ⟨hl, hu⟩ := _root_.Cslib.Algorithms.Lean.Numerical.StochasticRounding.abs_sub_le_of_normal
    ht hlo hhi (toNeighbors hpair)
  exact ⟨_, _, hpair, endpoints_of_abs (by positivity) hl hu⟩

private theorem subnormal_spec (t : ℕ) (ht : 1 ≤ t) (qmin qmax : ℤ)
    (hq : qmin ≤ qmax) :
    let η : ℝ := (2 : ℝ) ^ qmin
    IsLeast {r : ℝ | IsFloatIn t qmin qmax r ∧ 0 < r} η ∧
    IsRoundingPair {r : ℝ | IsFloatIn t qmin qmax r} (η / 2) 0 η ∧
    (law (η / 2) 0 η).real {0} = 1 / 2 ∧
    (law (η / 2) 0 η).real {η} = 1 / 2 ∧
    (∀ r : ℝ, r = 0 ∨ r = η → ∃ δ : ℝ, r = (η / 2) * (1 + δ) ∧ |δ| = 1) ∧
    (2 ≤ t → 2 * (2 : ℝ) ^ (-(t : ℤ)) < 1) := by
  dsimp only
  let η : ℝ := (2 : ℝ) ^ qmin
  have hη : 0 < η := two_zpow_pos qmin
  have ht2 : (1 : ℤ) < 2 ^ t := by
    calc
      1 < (2 : ℤ) ^ 1 := by norm_num
      _ ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) ht
  have hηF : IsFloatIn t qmin qmax η := ⟨1, qmin, by simpa, le_rfl, hq, by simp [η]⟩
  have h0F : IsFloatIn t qmin qmax (0 : ℝ) :=
    ⟨0, qmin, by simp, le_rfl, hq, by simp⟩
  have hmin : IsLeast {r : ℝ | IsFloatIn t qmin qmax r ∧ 0 < r} η := by
    refine ⟨⟨hηF, hη⟩, ?_⟩
    rintro r ⟨⟨m, e, _, he, _, rfl⟩, hr⟩
    have hm : (0 : ℝ) < m := (mul_pos_iff_of_pos_right (two_zpow_pos e)).mp hr
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
    calc
      η ≤ (2 : ℝ) ^ e := zpow_le_zpow_right₀ (by norm_num) he
      _ ≤ (m : ℝ) * 2 ^ e := by nlinarith [two_zpow_pos (K := ℝ) e]
  have hpair : IsRoundingPair {r : ℝ | IsFloatIn t qmin qmax r} (η / 2) 0 η := by
    constructor
    · refine ⟨⟨h0F, by change 0 ≤ η / 2; linarith⟩, ?_⟩
      rintro r ⟨hr, hle⟩
      by_contra h
      have hpos : 0 < r := lt_of_not_ge h
      have := hmin.2 ⟨hr, hpos⟩
      change r ≤ η / 2 at hle
      linarith
    · refine ⟨⟨hηF, by change η / 2 ≤ η; linarith⟩, ?_⟩
      rintro r ⟨hr, hle⟩
      exact hmin.2 ⟨hr, lt_of_lt_of_le (by linarith) hle⟩
  have hp : (probabilityUp (η / 2) 0 η : ℝ) = 1 / 2 := by
    rw [probabilityUp_eq _ _ _ _ hpair]
    field_simp
    ring
  refine ⟨hmin, hpair, ?_, ?_, ?_, ?_⟩
  · convert bernoulliMeasure_real_apply_of_notMem_of_mem
      (probabilityUp (η / 2) 0 η) (measurableSet_singleton (0 : ℝ))
      (by simpa using hη.ne') (Set.mem_singleton (0 : ℝ)) using 1
    · rfl
    · norm_num [hp]
  · simpa [law, hp] using bernoulliMeasure_real_apply_of_mem_of_notMem
      (probabilityUp (η / 2) 0 η) (measurableSet_singleton η)
      (Set.mem_singleton η) (by simpa using hη.ne)
  · intro r hr
    rcases hr with rfl | rfl
    · exact ⟨-1, by ring, by norm_num⟩
    · exact ⟨1, by ring, by norm_num⟩
  · intro ht'
    have he : (2 : ℝ) ^ (-(t : ℤ)) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have he' : 2 * (2 : ℝ) ^ (-(t : ℤ)) ≤ 1 / 2 := by
      calc
        _ ≤ 2 * (2 : ℝ) ^ (-2 : ℤ) := by linarith
        _ = 1 / 2 := by norm_num
    linarith

private theorem midpoint (lower upper x : ℝ) :
    ((∫ r : ℝ, r ∂bernoulliMeasure upper lower ⟨(1 : ℝ) / 2, by norm_num⟩) = x ↔
      x = (lower + upper) / 2) := by
  rw [integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  constructor <;> intro h <;> linarith

/-- **Proportional stochastic rounding.** For an input $x$ with greatest and least representable
neighbors, rounding selects the upper neighbor with probability
$(x - \mathrm{lower}) / (\mathrm{upper} - \mathrm{lower})$ and the lower neighbor with complementary
probability. Representable inputs round exactly, and the expectation is the input. For every natural
number $n$, `seeds n` is a probability measure on $\mathbb R^n$ under which the $n$ coordinates are
independent and each uniformly distributed on $[0, 1]$.

For binary precision $t \ge 1$, every endpoint $r$ satisfies $r = x (1 + \delta)$ with
$|\delta| \le 2 \cdot 2^{-t}$ for unbounded exponents, and within the normal range of a bounded
format. At half the smallest positive representable value (the smallest positive subnormal when
$t \ge 2$), both outcomes have relative error magnitude one (exceeding that bound when $t \ge 2$).
Equal-probability endpoint rounding is unbiased precisely at the midpoint of a nontrivial gap.
Neighbor existence is explicit for arbitrary sets; bounded formats have exponent bounds
$q_{\min} \le q_{\max}$, with last-place exponents as in `IsFloatIn`.

Source: generalising M. P. Connolly, N. J. Higham and T. Mary, *Stochastic rounding and its
probabilistic backward error analysis*, SIAM J. Sci. Comput. 43(1):A566–A585 (2021), §1,
(1.1)–(1.2) (proportional mode 2), and §2, (2.4a)–(2.4b), stated there for a binary
floating-point system; the subnormal example and the midpoint criterion are not in the source,
https://eprints.maths.manchester.ac.uk/2763/1/paper.pdf. -/
public theorem stochastic_rounding_specification :
    (∀ (F : Set ℝ) (x lower upper : ℝ), IsRoundingPair F x lower upper →
      (probabilityUp x lower upper : ℝ) = (x - lower) / (upper - lower) ∧
      IsProbabilityMeasure (law x lower upper) ∧
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map (round x lower upper) =
        law x lower upper ∧
      (∀ᵐ r ∂law x lower upper, r ∈ F ∧ (r = lower ∨ r = upper)) ∧
      (x ∉ F →
        (law x lower upper).real {upper} = (x - lower) / (upper - lower) ∧
        (law x lower upper).real {lower} = 1 - (x - lower) / (upper - lower)) ∧
      (x ∈ F → law x lower upper = Measure.dirac x) ∧
      (∫ r, r ∂law x lower upper) = x) ∧
    (∀ n : ℕ, IsProbabilityMeasure (seeds n) ∧
      iIndepFun (fun (i : Fin n) (ω : Fin n → ℝ) => ω i) (seeds n) ∧
      ∀ i : Fin n, (seeds n).map (fun ω => ω i) =
        volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    (∀ (t : ℕ) (_ht : 1 ≤ t) (x : ℝ),
      (∃ δ : ℝ, fl t x = x * (1 + δ) ∧ |δ| ≤ (2 : ℝ) ^ (-(t : ℤ))) ∧
      ∃ lower upper : ℝ,
      IsRoundingPair {r : ℝ | IsFloat t r} x lower upper ∧
      ∀ r : ℝ, r = lower ∨ r = upper →
        ∃ δ : ℝ, r = x * (1 + δ) ∧ |δ| ≤ 2 * (2 : ℝ) ^ (-(t : ℤ))) ∧
    (∀ (t : ℕ) (_ht : 1 ≤ t) (qmin qmax : ℤ) (_hq : qmin ≤ qmax) (x : ℝ),
      (2 : ℝ) ^ (qmin + ((t : ℤ) - 1)) ≤ |x| →
      |x| ≤ ((2 : ℝ) ^ t - 1) * (2 : ℝ) ^ qmax →
      ∃ lower upper : ℝ,
        IsRoundingPair {r : ℝ | IsFloatIn t qmin qmax r} x lower upper ∧
        ∀ r : ℝ, r = lower ∨ r = upper →
          ∃ δ : ℝ, r = x * (1 + δ) ∧ |δ| ≤ 2 * (2 : ℝ) ^ (-(t : ℤ))) ∧
    (∀ (t : ℕ) (_ht : 1 ≤ t) (qmin qmax : ℤ) (_hq : qmin ≤ qmax),
      let η : ℝ := (2 : ℝ) ^ qmin
      IsLeast {r : ℝ | IsFloatIn t qmin qmax r ∧ 0 < r} η ∧
      IsRoundingPair {r : ℝ | IsFloatIn t qmin qmax r} (η / 2) 0 η ∧
      (law (η / 2) 0 η).real {0} = 1 / 2 ∧
      (law (η / 2) 0 η).real {η} = 1 / 2 ∧
      (∀ r : ℝ, r = 0 ∨ r = η → ∃ δ : ℝ, r = (η / 2) * (1 + δ) ∧ |δ| = 1) ∧
      (2 ≤ t → 2 * (2 : ℝ) ^ (-(t : ℤ)) < 1)) ∧
    (∀ (F : Set ℝ) (x lower upper : ℝ), IsRoundingPair F x lower upper →
      lower < upper →
      ((∫ r : ℝ, r ∂bernoulliMeasure upper lower ⟨(1 : ℝ) / 2, by norm_num⟩) = x ↔
        x = (lower + upper) / 2))
    := by
  exact ⟨law_spec, seeds_spec, unbounded_spec, bounded_spec, subnormal_spec,
    fun _ x lower upper _ _ => midpoint lower upper x⟩

end Cslib.Algorithms.Lean.FloatingPoint.StochasticRounding
