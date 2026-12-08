/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real


/-!
# Upper bound for stacked horizontal segments

For `t ≥ 2` and `s, c > 0`, the union `P_{s,t,c} = [0, s] × {c, 2c, …, tc}` of `t`
horizontal segments has continuous Turán number `O(s ^ (1 / t) * n ^ (2 - 1 / t))`. The upper
bound counts, for each vertical section of an open avoiding set, the `t`-tuples of heights with
gaps of at least `c` lying in the section; Fubini's theorem computes the resulting volume in the
two orders, and Hölder's inequality turns the two-sided estimate into the claimed bound.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1
  (arXiv:2105.04864), Theorem 4.9.
-/

namespace MetaMathlibExt

open Set MeasureTheory

open scoped ENNReal

@[expose] public section

/-- An expanding map through the horizontal sections at heights with gaps of at least `c`
gives a copy of the stacked segments. -/
private theorem stacked_contains_of_fiber {S : Set (ℝ × ℝ)} {t : ℕ} {s c : ℝ} (hc : 0 < c)
    {z : Fin t → ℝ} (hz : ∀ i j : Fin t, i < j → z i + (((j : ℕ) : ℝ) - (i : ℕ)) * c ≤ z j)
    {g : ℝ → ℝ}
    (hgU : ∀ x ∈ Icc 0 s, ∀ i, (g x, z i) ∈ S)
    (hge : ∀ x ∈ Icc 0 s, ∀ x' ∈ Icc 0 s, x' < x → x - x' ≤ g x - g x') :
    PointSetContainsPattern S {p : ℝ × ℝ | p.1 ∈ Icc 0 s ∧
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ t ∧ p.2 = i * c} := by
  classical
  let fY : ℝ → ℝ := fun y => if h : ⌊y / c⌋₊ - 1 < t then z ⟨⌊y / c⌋₊ - 1, h⟩ else 0
  have hfY : ∀ i : ℕ, (hi1 : 1 ≤ i) → (hit : i ≤ t) → fY (i * c) = z ⟨i - 1, by omega⟩ := by
    intro i hi1 hit
    have : ⌊(i : ℝ) * c / c⌋₊ = i := by
      rw [mul_div_cancel_right₀ _ hc.ne']
      exact Nat.floor_natCast i
    simp only [fY, this]
    exact dite_eq_left (by omega)
  refine ⟨g, fY, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    exact hge _ hp.1 _ hq.1 hpq
  · intro p hp q hq hpq
    obtain ⟨-, i, hi1, hit, hpi⟩ := hp
    obtain ⟨-, j, hj1, hjt, hqj⟩ := hq
    rw [hpi, hqj] at hpq ⊢
    have hji : j < i := by exact_mod_cast lt_of_mul_lt_mul_right hpq hc.le
    rw [hfY i hi1 hit, hfY j hj1 hjt]
    have := hz ⟨j - 1, by omega⟩ ⟨i - 1, by omega⟩ (by simp only [Fin.mk_lt_mk]; omega)
    simp only at this
    rw [Nat.cast_sub hj1, Nat.cast_sub hi1] at this
    push_cast at this
    linarith
  · rintro p ⟨hp1, i, hi1, hit, hpi⟩
    rw [hpi, hfY i hi1 hit]
    exact hgU _ hp1 _

/-- The common part of the horizontal sections at heights with gaps of at least `c` has
measure at most `s` in a set avoiding the stacked segments. -/
private theorem fiber_volume_le_of_stacked_free {S : Set (ℝ × ℝ)} {t : ℕ} {s c n : ℝ}
    (ht : 2 ≤ t) (hc : 0 < c)
    (hS : IsOpen S) (hSn : S ⊆ Icc 0 n ×ˢ Icc 0 n)
    (hfree : ¬ PointSetContainsPattern S {p : ℝ × ℝ | p.1 ∈ Icc 0 s ∧
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ t ∧ p.2 = i * c})
    {z : Fin t → ℝ} (hz : ∀ i j : Fin t, i < j → z i + (((j : ℕ) : ℝ) - (i : ℕ)) * c ≤ z j) :
    volume {x : ℝ | ∀ i, (x, z i) ∈ S} ≤ ENNReal.ofReal s := by
  rcases lt_or_ge s 0 with hsneg | hsnn
  · exfalso
    apply hfree
    have hP : {p : ℝ × ℝ | p.1 ∈ Icc 0 s ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ t ∧ p.2 = i * c} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun p hp => by
        obtain ⟨hx0, hxs⟩ := Set.mem_Icc.mp hp.1
        linarith
    rw [hP]
    exact pointSetContainsPattern_empty S
  · by_contra! hvol
    have hUopen : IsOpen {x : ℝ | ∀ i, (x, z i) ∈ S} := by
      have hEq : {x : ℝ | ∀ i, (x, z i) ∈ S} = ⋂ i, (fun x : ℝ => (x, z i)) ⁻¹' S := by
        ext x
        simp
      rw [hEq]
      exact isOpen_iInter_of_finite fun i => hS.preimage (continuous_id.prodMk continuous_const)
    have hUsub : {x : ℝ | ∀ i, (x, z i) ∈ S} ⊆ Icc 0 n :=
      fun x hx => (hSn (hx ⟨0, by omega⟩)).1
    have hnpos : 0 < n := by
      have hle : volume {x : ℝ | ∀ i, (x, z i) ∈ S} ≤ ENNReal.ofReal n :=
        (measure_mono hUsub).trans (by rw [Real.volume_Icc, sub_zero])
      have hlt : ENNReal.ofReal s < ENNReal.ofReal n := lt_of_lt_of_le hvol hle
      have hsn : s < n := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hsnn).mp hlt
      linarith
    obtain ⟨y₀, hy₀⟩ := Set.nonempty_Ioo.mpr hnpos
    have hTop : IsOpen ({x : ℝ | ∀ i, (x, z i) ∈ S} ×ˢ Ioo 0 n) :=
      hUopen.prod isOpen_Ioo
    have hTsub : {x : ℝ | ∀ i, (x, z i) ∈ S} ×ˢ Ioo 0 n ⊆ Icc 0 n ×ˢ Icc 0 n :=
      Set.prod_mono hUsub Ioo_subset_Icc_self
    have hsec : {x : ℝ | (x, y₀) ∈ {x : ℝ | ∀ i, (x, z i) ∈ S} ×ˢ Ioo 0 n} =
        {x : ℝ | ∀ i, (x, z i) ∈ S} :=
      ext fun x => ⟨fun h => h.1, fun h => ⟨h, hy₀⟩⟩
    have hcontains : PointSetContainsPattern ({x : ℝ | ∀ i, (x, z i) ∈ S} ×ˢ Ioo 0 n)
        (Icc 0 (0 + s) ×ˢ ({y₀} : Set ℝ)) := by
      by_contra hfree'
      have hle := volume_section_le_of_segment_free (a := 0) (b := y₀) (c := s) hsnn
        hTop hTsub hfree' y₀ (Ioo_subset_Icc_self hy₀)
      rw [hsec] at hle
      exact (not_le_of_gt hvol) hle
    rw [zero_add] at hcontains
    obtain ⟨fX, fY, hXmono, -, hmaps⟩ := pointSetContainsPattern_iff_monotoneOn.mp hcontains
    have hfst : Prod.fst '' (Icc 0 s ×ˢ ({y₀} : Set ℝ)) = Icc 0 s := by
      ext x
      constructor
      · rintro ⟨p, ⟨hp1, -⟩, rfl⟩
        exact hp1
      · intro hx
        refine ⟨(x, y₀), ⟨hx, ?_⟩, rfl⟩
        simp
    rw [hfst] at hXmono
    have hge : ∀ x ∈ Icc 0 s, ∀ x' ∈ Icc 0 s, x' < x → x - x' ≤ fX x - fX x' := by
      intro x hx x' hx' hlt
      have h := hXmono hx' hx hlt.le
      simp only at h
      linarith
    have hgU : ∀ x ∈ Icc 0 s, ∀ i, (fX x, z i) ∈ S := by
      intro x hx i
      have hmem : (x, y₀) ∈ Icc 0 s ×ˢ ({y₀} : Set ℝ) := ⟨hx, by simp⟩
      exact (hmaps hmem).1 i
    exact hfree (stacked_contains_of_fiber hc hz hgU hge)

/-- The upper bound for one open set avoiding the stacked segments, before taking the
supremum. -/
private theorem volume_le_of_stacked_free {t : ℕ} (ht : 2 ≤ t) {s c n : ℝ} (hs : 0 < s)
    (hc : 0 < c) (hn : 1 ≤ n) {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) (hSn : S ⊆ Icc 0 n ×ˢ Icc 0 n)
    (hfree : ¬ PointSetContainsPattern S {p : ℝ × ℝ | p.1 ∈ Icc 0 s ∧
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ t ∧ p.2 = i * c}) :
    volume.real S ≤ t * s ^ (1 / t : ℝ) * n ^ (2 - 1 / t : ℝ) + t * c * n := by
  have hSm : MeasurableSet S := hS.measurableSet
  have hmem : ∀ {x y : ℝ}, (x, y) ∈ S → x ∈ Icc 0 n ∧ y ∈ Icc 0 n := fun h => hSn h
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn
  have hn' : (0 : ℝ) ≤ n := hn0.le
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  set m : ℝ → ENNReal := fun x => volume {y : ℝ | (x, y) ∈ S} with hm_def
  have hvolS : volume S = ∫⁻ x, m x := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hSm]
    rfl
  set W : Set (ℝ × (Fin t → ℝ)) := {q | (∀ i, (q.1, q.2 i) ∈ S) ∧
    ∀ i j : Fin t, i < j → q.2 i + (((j : ℕ) : ℝ) - (i : ℕ)) * c ≤ q.2 j} with hW_def
  have hWm : MeasurableSet W := by
    have : W = (⋂ i, {q : ℝ × (Fin t → ℝ) | (q.1, q.2 i) ∈ S}) ∩
        ⋂ i, ⋂ j, {q : ℝ × (Fin t → ℝ) | i < j →
          q.2 i + (((j : ℕ) : ℝ) - (i : ℕ)) * c ≤ q.2 j} := by
      ext q
      simp [W]
    rw [this]
    refine (MeasurableSet.iInter fun i => ?_).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
    · exact hSm.preimage (by fun_prop)
    · by_cases hij : i < j
      · simp only [hij, true_imp_iff]
        exact measurableSet_le (by fun_prop) (by fun_prop)
      · simp [hij]
  have volume_gaps_ge : ∀ {U : Set ℝ} {n : ℝ}, U ⊆ Icc 0 n → ∀ {t : ℕ}, 1 ≤ t →
      ∀ {c : ℝ}, 0 ≤ c → ENNReal.ofReal ((volume U).toReal / t - c) ^ t ≤
      volume {z : Fin t → ℝ | (∀ i, z i ∈ U) ∧
        ∀ i j : Fin t, i < j → z i + (((j : ℕ) : ℝ) - (i : ℕ)) * c ≤ z j} := by
    intro U n hUn t ht c hc
    set m := (volume U).toReal with hm
    have hUfin : volume U ≠ ∞ := measure_ne_top_of_subset hUn (by simp [Real.volume_Icc])
    rcases le_or_gt (m / t - c) 0 with hneg | hpos
    · rw [ENNReal.ofReal_of_nonpos hneg, zero_pow (by omega)]
      exact zero_le
    have hn : 0 ≤ n := by
      by_contra hn
      have : U = ∅ := eq_empty_of_forall_notMem fun x hx => hn ((hUn hx).1.trans (hUn hx).2)
      simp [m, this] at hpos
      have : (0 : ℝ) < t := by exact_mod_cast ht
      linarith
    set F : ℝ → ℝ := fun a => (volume (U ∩ Iio a)).toReal with hF
    have hfin : ∀ a, volume (U ∩ Iio a) ≠ ∞ := fun a =>
      measure_ne_top_of_subset inter_subset_left hUfin
    have hFle : ∀ a' a, a' ≤ a → F a ≤ F a' + (a - a') := by
      intro a' a haa
      have h1 : U ∩ Iio a ⊆ (U ∩ Iio a') ∪ Ico a' a := fun y hy => by
        by_cases hy' : y < a'
        · exact Or.inl ⟨hy.1, hy'⟩
        · exact Or.inr ⟨not_lt.1 hy', hy.2⟩
      have h2 := (measure_mono (μ := volume) h1).trans (measure_union_le _ _)
      rw [Real.volume_Ico] at h2
      have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin a', ENNReal.ofReal_ne_top⟩) h2
      rwa [ENNReal.toReal_add (hfin a') ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by linarith)] at h3
    have hFmono : Monotone F := fun a' a haa => ENNReal.toReal_mono (hfin a)
      (measure_mono (μ := volume) (inter_subset_inter_right _ (Iio_subset_Iio haa)))
    have hFcont : Continuous F := by
      refine (LipschitzWith.of_le_add fun s s' => ?_).continuous
      rcases le_total s' s with h | h
      · have := hFle s' s h
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith
      · have := hFmono h
        linarith [dist_nonneg (x := s) (y := s')]
    have hF0 : F 0 = 0 := by
      have : U ∩ Iio 0 = ∅ := eq_empty_of_forall_notMem fun x hx =>
        absurd (hUn hx.1).1 (not_le.2 hx.2)
      simp [F, this]
    have hFn : F (n + 1) = m := by
      have : U ∩ Iio (n + 1) = U := inter_eq_left.2 fun x hx => by
        simp only [mem_Iio]
        linarith [(hUn hx).2]
      simp [F, this, m]
    have htpos : (0 : ℝ) < t := by exact_mod_cast ht
    have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
    have hsplit : ∀ k : ℕ, k ≤ t → ∃ a ∈ Icc 0 (n + 1), F a = k * m / t := fun k hk => by
      refine intermediate_value_Icc (by linarith) hFcont.continuousOn ⟨?_, ?_⟩
      · rw [hF0]
        positivity
      · rw [hFn, div_le_iff₀ htpos]
        have : (k : ℝ) ≤ t := by exact_mod_cast hk
        nlinarith
    choose! α hα using hsplit
    set Ui : Fin t → Set ℝ := fun k => U ∩ Ico (α k) (α ((k : ℕ) + 1) - c) with hUi_def
    have hUi : ∀ k : Fin t, ENNReal.ofReal (m / t - c) ≤ volume (Ui k) := by
      intro k
      have hk1 : (k : ℕ) + 1 ≤ t := k.2
      have hk0 : (k : ℕ) ≤ t := k.2.le
      have hFa1 := (hα _ hk1).2
      have hFa0 := (hα _ hk0).2
      have h1 : U ∩ Iio (α ((k : ℕ) + 1) - c) ⊆ Ui k ∪ (U ∩ Iio (α k)) := fun y hy => by
        by_cases hy' : y < α k
        · exact Or.inr ⟨hy.1, hy'⟩
        · exact Or.inl ⟨hy.1, not_lt.1 hy', hy.2⟩
      have hUifin : volume (Ui k) ≠ ∞ := measure_ne_top_of_subset inter_subset_left hUfin
      have h2 := (measure_mono (μ := volume) h1).trans (measure_union_le _ _)
      have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hUifin, hfin _⟩) h2
      rw [ENNReal.toReal_add hUifin (hfin _)] at h3
      have h4 := hFle (α ((k : ℕ) + 1) - c) (α ((k : ℕ) + 1)) (by linarith)
      change F (α ((k : ℕ) + 1) - c) ≤ (volume (Ui k)).toReal + F (α k) at h3
      rw [← ENNReal.ofReal_toReal hUifin]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hFa1] at h4
      rw [hFa0] at h3
      push_cast at h4
      have : ((k : ℝ) + 1) * m / t = k * m / t + m / t := by ring
      linarith
    have gap_chain : ∀ {t : ℕ} (z : Fin t → ℝ) (c : ℝ),
        (∀ i j : Fin t, (j : ℕ) = i + 1 → z i + c ≤ z j) →
        ∀ i j : Fin t, i < j → z i + (((j : ℕ) : ℝ) - (i : ℕ)) * c ≤ z j := by
      intro t z c h
      suffices H : ∀ d : ℕ, ∀ i j : Fin t, (j : ℕ) = i + d → z i + (d : ℝ) * c ≤ z j by
        intro i j hij
        have hij' : (i : ℕ) ≤ j := le_of_lt hij
        have := H ((j : ℕ) - i) i j (by omega)
        rwa [Nat.cast_sub hij'] at this
      intro d
      induction d with
      | zero =>
        intro i j hij
        have : i = j := Fin.ext (by omega)
        simp [this]
      | succ d ih =>
        intro i j hij
        have hlt : (i : ℕ) + d < t := by omega
        have h1 := ih i ⟨i + d, hlt⟩ rfl
        have h2 := h ⟨i + d, hlt⟩ j (by simp only; omega)
        push_cast
        linarith
    have hbox : univ.pi Ui ⊆ {z : Fin t → ℝ | (∀ i, z i ∈ U) ∧
        ∀ i j : Fin t, i < j → z i + (((j : ℕ) : ℝ) - (i : ℕ)) * c ≤ z j} := by
      intro z hz
      have hz' : ∀ k, z k ∈ Ui k := fun k => hz k (mem_univ k)
      refine ⟨fun i => (hz' i).1, gap_chain z c fun i j hij => ?_⟩
      have h1 := (hz' i).2.2
      have h2 := (hz' j).2.1
      rw [hij] at h2
      linarith
    calc ENNReal.ofReal (m / t - c) ^ t = ∏ _k : Fin t, ENNReal.ofReal (m / t - c) := by simp
      _ ≤ ∏ k, volume (Ui k) := Finset.prod_le_prod fun k _ => hUi k
      _ = volume (univ.pi Ui) := (volume_pi_pi Ui).symm
      _ ≤ _ := measure_mono hbox
  have hW_ge : ∫⁻ x, ENNReal.ofReal ((m x).toReal / t - c) ^ t ≤ volume W := by
    rw [Measure.volume_eq_prod ℝ (Fin t → ℝ), Measure.prod_apply hWm]
    refine lintegral_mono fun x => ?_
    exact volume_gaps_ge (fun y hy => (hmem hy).2) (by omega) hc.le
  have hW_le : volume W ≤ ENNReal.ofReal s * ENNReal.ofReal n ^ t := by
    rw [Measure.volume_eq_prod ℝ (Fin t → ℝ), Measure.prod_apply_symm hWm]
    have hbox : MeasurableSet (univ.pi fun _ : Fin t => Icc 0 n) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Icc
    calc ∫⁻ z, volume ((fun x => (x, z)) ⁻¹' W)
        ≤ ∫⁻ z, (univ.pi fun _ : Fin t => Icc 0 n).indicator
            (fun _ => ENNReal.ofReal s) z := lintegral_mono fun z => ?_
      _ = ENNReal.ofReal s * volume (univ.pi fun _ : Fin t => Icc 0 n) :=
          lintegral_indicator_const hbox _
      _ = ENNReal.ofReal s * ENNReal.ofReal n ^ t := by
          rw [volume_pi_pi]
          simp [Real.volume_Icc]
    by_cases hz : z ∈ univ.pi fun _ : Fin t => Icc 0 n
    · rw [indicator_of_mem hz]
      by_cases hgap : ∀ i j : Fin t, i < j → z i + (((j : ℕ) : ℝ) - (i : ℕ)) * c ≤ z j
      · have hfib : (fun x => (x, z)) ⁻¹' W = {x : ℝ | ∀ i, (x, z i) ∈ S} := by
          ext x
          exact ⟨fun h => h.1, fun h => ⟨h, hgap⟩⟩
        rw [hfib]
        exact fiber_volume_le_of_stacked_free ht hc hS hSn hfree hgap
      · have : (fun x => (x, z)) ⁻¹' W = ∅ := eq_empty_of_forall_notMem fun x hx => hgap hx.2
        simp [this]
    · rw [indicator_of_notMem hz]
      have : (fun x => (x, z)) ⁻¹' W = ∅ := eq_empty_of_forall_notMem fun x hx =>
        hz fun i _ => (hmem (hx.1 i)).2
      simp [this]
  set A : Set ℝ := Icc 0 n with hA_def
  have hvolA : volume A = ENNReal.ofReal n := by
    rw [hA_def, Real.volume_Icc, sub_zero]
  set h : ℝ → ENNReal := fun x => ENNReal.ofReal ((m x).toReal / t - c) with hh_def
  have hmeas_m : Measurable m := measurable_measure_prodMk_left hSm
  have hmeas_h : Measurable h :=
    ENNReal.measurable_ofReal.comp ((hmeas_m.ennreal_toReal.div_const _).sub_const _)
  have hm_fin : ∀ x, m x ≤ ENNReal.ofReal n := fun x =>
    (measure_mono (μ := volume) (s := {y : ℝ | (x, y) ∈ S}) (t := Icc 0 n)
      (fun y hy => (hmem hy).2)).trans (by rw [Real.volume_Icc, sub_zero])
  have hm_supp : Function.support m ⊆ A := by
    intro x hx
    by_contra hxA
    have : {y : ℝ | (x, y) ∈ S} = ∅ :=
      eq_empty_of_forall_notMem fun y hy => hxA ((hmem hy).1)
    exact hx (by simp [m, this])
  have hm_le : ∀ x, m x ≤ t * (h x + ENNReal.ofReal c) := by
    intro x
    have hfin : m x ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hm_fin x)
    have hhfin : h x ≠ ∞ := ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal hhfin, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hc.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hh_def, ENNReal.toReal_ofReal']
    calc (m x).toReal = t * ((m x).toReal / t - c + c) := by field_simp; ring
      _ ≤ t * (max ((m x).toReal / t - c) 0 + c) := by gcongr; exact le_max_left _ _
  have hint1 : ∫⁻ x, m x ≤ t * ((∫⁻ x in A, h x) + ENNReal.ofReal c * ENNReal.ofReal n) := by
    rw [← setLIntegral_eq_of_support_subset hm_supp]
    calc ∫⁻ x in A, m x ≤ ∫⁻ x in A, t * (h x + ENNReal.ofReal c) := lintegral_mono fun x => hm_le x
      _ = t * ((∫⁻ x in A, h x) + ENNReal.ofReal c * ENNReal.ofReal n) := by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top t),
          lintegral_add_right _ measurable_const, setLIntegral_const, hvolA]
  have ht1 : (1 : ℝ) < t := by exact_mod_cast ht
  have hq : (t : ℝ).HolderConjugate ((t : ℝ) / (t - 1)) := .conjExponent ht1
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict A) hq
    hmeas_h.aemeasurable (aemeasurable_const (b := (1 : ENNReal)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul] at hHolder
  have hY : ∫⁻ a in A, h a ^ (t : ℝ) ≤ ENNReal.ofReal (s * n ^ t) := by
    calc ∫⁻ a in A, h a ^ (t : ℝ) ≤ ∫⁻ a, h a ^ (t : ℝ) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ a, h a ^ t := by simp_rw [ENNReal.rpow_natCast]
      _ ≤ volume W := hW_ge
      _ ≤ ENNReal.ofReal s * ENNReal.ofReal n ^ t := hW_le
      _ = ENNReal.ofReal (s * n ^ t) := by
        rw [← ENNReal.ofReal_pow hn', ← ENNReal.ofReal_mul hs.le]
  have hX : ∫⁻ a in A, h a ≤ ENNReal.ofReal ((s * n ^ t) ^ (1 / t : ℝ) *
      n ^ (1 / (t / (t - 1)) : ℝ)) := by
    refine hHolder.trans ?_
    rw [hvolA, ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    gcongr
  have hfinal : volume S ≤ ENNReal.ofReal (t * ((s * n ^ t) ^ (1 / t : ℝ) *
      n ^ (1 / (t / (t - 1)) : ℝ) + c * n)) := by
    rw [hvolS]
    refine hint1.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hc.le]
    gcongr
  have hreal : volume.real S ≤ t * ((s * n ^ t) ^ (1 / t : ℝ) *
      n ^ (1 / (t / (t - 1)) : ℝ) + c * n) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hfinal
  have hB : (s * n ^ t) ^ (1 / t : ℝ) * n ^ (1 / (t / (t - 1)) : ℝ) =
      s ^ (1 / t : ℝ) * n ^ (2 - 1 / t : ℝ) := by
    have ht0 : (t : ℝ) ≠ 0 := htpos.ne'
    have ht1' : (t : ℝ) - 1 ≠ 0 := by linarith
    rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    congr 1
    rw [← Real.rpow_natCast n t, ← Real.rpow_mul hn', ← Real.rpow_add hn0]
    congr 1
    field_simp
    ring
  rw [hB] at hreal
  calc volume.real S ≤ t * (s ^ (1 / t : ℝ) * n ^ (2 - 1 / t : ℝ) + c * n) := hreal
    _ = t * s ^ (1 / t : ℝ) * n ^ (2 - 1 / t : ℝ) + t * c * n := by ring

/-- **Upper bound for stacked horizontal segments.** Let $t \ge 2$ be a natural number, let
$s, c > 0$ be real numbers, and let $P_{s,t,c} = [0, s] \times \{c, 2c, \dots, tc\}$ be the union
of the $t$ horizontal segments of length $s$ at heights $c, 2c, \dots, tc$. Then
$\operatorname{opx}(n, P_{s,t,c}) = O(s^{1/t} n^{2 - 1/t})$ as the real number $n$ tends to
infinity, with $s$, $t$ and $c$ fixed.

Since $s$ is fixed, the factor $s^{1/t}$ only changes the implied constant.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Theorem 4.9
(`integers-2024-A1-thm-4-9`); `P_{s,t,c}` as defined before Theorem 4.7. -/
public theorem opx_stacked_segments_isBigO {t : ℕ} (ht : 2 ≤ t) {s c : ℝ} (hs : 0 < s)
    (hc : 0 < c) :
    (fun n : ℝ => opx n {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 s ∧
        ∃ i : ℕ, 1 ≤ i ∧ i ≤ t ∧ p.2 = i * c}) =O[Filter.atTop]
      (fun n : ℝ => s ^ (1 / t : ℝ) * n ^ (2 - 1 / t : ℝ)) := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have hbound : ∀ n : ℝ, 1 ≤ n → opx n {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 s ∧
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ t ∧ p.2 = i * c} ≤
      t * s ^ (1 / t : ℝ) * n ^ (2 - 1 / t : ℝ) + t * c * n := by
    intro n hn
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn
    have hnonneg : (0 : ℝ) ≤ t * s ^ (1 / t : ℝ) * n ^ (2 - 1 / t : ℝ) + t * c * n := by
      positivity
    refine (opx_le_iff hnonneg).2 fun S hS hSn hfree => ?_
    exact volume_le_of_stacked_free ht hs hc hn hS hSn hfree
  have hpow : ∀ n : ℝ, 1 ≤ n → n ≤ n ^ (2 - 1 / t : ℝ) := by
    intro n hn
    have h1t : (1 : ℝ) / t ≤ 1 := (div_le_one htpos).mpr ht1
    have he : (1 : ℝ) ≤ 2 - 1 / t := by linarith
    calc n = n ^ (1 : ℝ) := (Real.rpow_one n).symm
      _ ≤ n ^ (2 - 1 / t : ℝ) := Real.rpow_le_rpow_of_exponent_le hn he
  have hs' : s ^ (1 / t : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  rw [Asymptotics.isBigO_iff]
  refine ⟨t + t * c / s ^ (1 / t : ℝ), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with n hn
  have hgnonneg : (0 : ℝ) ≤ s ^ (1 / t : ℝ) * n ^ (2 - 1 / t : ℝ) := by positivity
  simp only [Real.norm_of_nonneg (opx_nonneg n _), Real.norm_of_nonneg hgnonneg]
  calc opx n {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 s ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ t ∧ p.2 = i * c}
      ≤ t * s ^ (1 / t : ℝ) * n ^ (2 - 1 / t : ℝ) + t * c * n := hbound n hn
    _ ≤ t * s ^ (1 / t : ℝ) * n ^ (2 - 1 / t : ℝ) + t * c * n ^ (2 - 1 / t : ℝ) := by
        have hle : n ≤ n ^ (2 - 1 / t : ℝ) := hpow n hn
        have htc : (0 : ℝ) ≤ t * c := by positivity
        have hmul := mul_le_mul_of_nonneg_left hle htc
        linarith
    _ = (t + t * c / s ^ (1 / t : ℝ)) * (s ^ (1 / t : ℝ) * n ^ (2 - 1 / t : ℝ)) := by
        field_simp

end

end MetaMathlibExt
