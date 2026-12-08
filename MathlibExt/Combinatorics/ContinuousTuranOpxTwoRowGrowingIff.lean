/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.MeanInequalities
import MathlibExt.Combinatorics.ContinuousTuranAvoidance

/-!
# Two-row patterns of growing width

For two-row patterns with least x-coordinate 0 and greatest x-coordinate `s(n)`,
`opx_two_row_growing_iff` shows that `opx(n, Q_n)` is `Ω(n^{2-o(1)})` if and only if
`s(n)` is `Ω(n^{1-o(1)})`, both stated as lower bounds `n^{2-ε}` and `n^{1-ε}` for every
`ε > 0` eventually in `n`.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, pp. 1–37,
  Proposition 6.4.
  <https://math.colgate.edu/~integers/y1/y1.pdf>
-/

namespace MetaMathlibExt

open Set MeasureTheory
open scoped ENNReal NNReal

@[expose] public section

private theorem nonneg_of_isLeast_isGreatest (s : ℝ → ℝ) (Q : ℝ → Set (ℝ × ℝ))
    (hmin : ∀ n, IsLeast (Prod.fst '' Q n) 0)
    (hmax : ∀ n, IsGreatest (Prod.fst '' Q n) (s n)) (n : ℝ) : 0 ≤ s n := by
  have hmem : s n ∈ Prod.fst '' Q n := (hmax n).1
  have hlb : ∀ x ∈ Prod.fst '' Q n, 0 ≤ x := (hmin n).2
  exact hlb _ hmem

private theorem exists_fst_zero (Q : ℝ → Set (ℝ × ℝ))
    (hmin : ∀ n, IsLeast (Prod.fst '' Q n) 0) (n : ℝ) :
    ∃ p ∈ Q n, p.1 = 0 := by
  obtain ⟨p, hp, hpx⟩ := (hmin n).1
  exact ⟨p, hp, hpx⟩

private theorem exists_fst_s (s : ℝ → ℝ) (Q : ℝ → Set (ℝ × ℝ))
    (hmax : ∀ n, IsGreatest (Prod.fst '' Q n) (s n)) (n : ℝ) :
    ∃ p ∈ Q n, p.1 = s n := by
  obtain ⟨p, hp, hpx⟩ := (hmax n).1
  exact ⟨p, hp, hpx⟩

private theorem volume_le_of_two_row_free {s n : ℝ} (hs : 0 ≤ s) (hn : 1 ≤ n)
    {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hSn : S ⊆ Set.Icc 0 n ×ˢ Set.Icc 0 n)
    (hfree : ¬ PointSetContainsPattern S (Set.Icc 0 s ×ˢ ({0, 1} : Set ℝ))) :
    MeasureTheory.volume.real S ≤ 2 * s ^ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ) + 2 * n := by
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hSm : MeasurableSet S := hS.measurableSet
  have hmem : ∀ {x y : ℝ}, (x, y) ∈ S → x ∈ Icc 0 n ∧ y ∈ Icc 0 n := by
    intro x y h
    exact Set.mem_prod.mp (hSn h)
  set m : ℝ → ℝ≥0∞ := fun x => volume {y : ℝ | (x, y) ∈ S} with hm_def
  have hvolS : volume S = ∫⁻ x, m x := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hSm]
    rfl
  set W : Set (ℝ × (Fin 2 → ℝ)) := {q | (∀ i, (q.1, q.2 i) ∈ S) ∧
    ∀ i j : Fin 2, i < j → q.2 i + (((j : ℕ) : ℝ) - (i : ℕ)) * 1 ≤ q.2 j} with hW_def
  have hWm : MeasurableSet W := by
    have : W = (⋂ i, {q : ℝ × (Fin 2 → ℝ) | (q.1, q.2 i) ∈ S}) ∩
        ⋂ i, ⋂ j, {q : ℝ × (Fin 2 → ℝ) | i < j →
          q.2 i + (((j : ℕ) : ℝ) - (i : ℕ)) * 1 ≤ q.2 j} := by
      ext q
      simp [hW_def]
    rw [this]
    refine (MeasurableSet.iInter fun i => ?_).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
    · exact hSm.preimage (by fun_prop)
    · by_cases hij : i < j
      · simp only [hij, true_imp_iff]
        exact measurableSet_le (by fun_prop) (by fun_prop)
      · simp [hij]
  have hW_ge : ∫⁻ x, ENNReal.ofReal ((m x).toReal / 2 - 1) ^ 2 ≤ volume W := by
    rw [Measure.volume_eq_prod ℝ (Fin 2 → ℝ), Measure.prod_apply hWm]
    refine lintegral_mono fun x => ?_
    have hUn : {y : ℝ | (x, y) ∈ S} ⊆ Icc 0 n := fun y hy => (hmem hy).2
    have hvol : ENNReal.ofReal ((volume {y : ℝ | (x, y) ∈ S}).toReal / 2 - 1) ^ 2 ≤
        volume {z : Fin 2 → ℝ | (∀ i, z i ∈ {y : ℝ | (x, y) ∈ S}) ∧
          ∀ i j : Fin 2, i < j → z i + (((j : ℕ) : ℝ) - (i : ℕ)) * 1 ≤ z j} := by
      set Mvol := (volume {y : ℝ | (x, y) ∈ S}).toReal with hMvol
      have ht2 : 1 ≤ (2 : ℕ) := one_le_two
      have hc1 : (0 : ℝ) ≤ 1 := zero_le_one
      have hUfin : volume {y : ℝ | (x, y) ∈ S} ≠ ∞ :=
        measure_ne_top_of_subset hUn (by simp [Real.volume_Icc])
      rcases le_or_gt (Mvol / 2 - 1) 0 with hneg | hpos
      · rw [ENNReal.ofReal_of_nonpos hneg, zero_pow (by omega)]
        exact zero_le
      have hnn0 : 0 ≤ n := by
        by_contra hnn
        have hempty : {y : ℝ | (x, y) ∈ S} = ∅ :=
          eq_empty_of_forall_notMem fun y hy => hnn ((hUn hy).1.trans (hUn hy).2)
        simp [Mvol, hempty] at hpos
        have h2pos : (0 : ℝ) < 2 := by norm_num
        linarith
      set F : ℝ → ℝ := fun a => (volume ({y : ℝ | (x, y) ∈ S} ∩ Iio a)).toReal with hF
      have hfin : ∀ a, volume ({y : ℝ | (x, y) ∈ S} ∩ Iio a) ≠ ∞ := fun a =>
        measure_ne_top_of_subset inter_subset_left hUfin
      have hFle : ∀ a' a, a' ≤ a → F a ≤ F a' + (a - a') := by
        intro a' a haa
        have h1 : {y : ℝ | (x, y) ∈ S} ∩ Iio a ⊆
            ({y : ℝ | (x, y) ∈ S} ∩ Iio a') ∪ Ico a' a := fun y hy => by
          by_cases hy' : y < a'
          · exact Or.inl ⟨hy.1, hy'⟩
          · exact Or.inr ⟨not_lt.1 hy', hy.2⟩
        have h2 := (measure_mono (μ := volume) h1).trans (measure_union_le _ _)
        rw [Real.volume_Ico] at h2
        have h3 := ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨hfin a', ENNReal.ofReal_ne_top⟩) h2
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
        have hempty0 : {y : ℝ | (x, y) ∈ S} ∩ Iio 0 = ∅ :=
          eq_empty_of_forall_notMem fun y hy =>
            absurd (hUn hy.1).1 (not_le.2 hy.2)
        simp [F, hempty0]
      have hFn : F (n + 1) = Mvol := by
        have hcap : {y : ℝ | (x, y) ∈ S} ∩ Iio (n + 1) = {y : ℝ | (x, y) ∈ S} :=
          inter_eq_left.2 fun y hy => by
            simp only [mem_Iio]
            linarith [(hUn hy).2]
        simp [F, hcap, Mvol]
      have htpos : (0 : ℝ) < 2 := by norm_num
      have hm0 : 0 ≤ Mvol := ENNReal.toReal_nonneg
      have hsplit : ∀ k : ℕ, k ≤ 2 → ∃ a ∈ Icc 0 (n + 1), F a = k * Mvol / 2 :=
        fun k hk => by
          refine intermediate_value_Icc (by linarith) hFcont.continuousOn ⟨?_, ?_⟩
          · rw [hF0]
            positivity
          · rw [hFn, div_le_iff₀ htpos]
            have hkle : (k : ℝ) ≤ 2 := by exact_mod_cast hk
            nlinarith
      choose! α hα using hsplit
      set Ui : Fin 2 → Set ℝ :=
        fun k => {y : ℝ | (x, y) ∈ S} ∩ Ico (α k) (α ((k : ℕ) + 1) - 1) with hUi_def
      have hUi : ∀ k : Fin 2, ENNReal.ofReal (Mvol / 2 - 1) ≤ volume (Ui k) := by
        intro k
        have hk1 : (k : ℕ) + 1 ≤ 2 := k.2
        have hk0 : (k : ℕ) ≤ 2 := k.2.le
        have hFa1 := (hα _ hk1).2
        have hFa0 := (hα _ hk0).2
        have h1 : {y : ℝ | (x, y) ∈ S} ∩ Iio (α ((k : ℕ) + 1) - 1) ⊆
            Ui k ∪ ({y : ℝ | (x, y) ∈ S} ∩ Iio (α k)) := fun y hy => by
          by_cases hy' : y < α k
          · exact Or.inr ⟨hy.1, hy'⟩
          · exact Or.inl ⟨hy.1, not_lt.1 hy', hy.2⟩
        have hUifin : volume (Ui k) ≠ ∞ :=
          measure_ne_top_of_subset inter_subset_left hUfin
        have h2 := (measure_mono (μ := volume) h1).trans (measure_union_le _ _)
        have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hUifin, hfin _⟩) h2
        rw [ENNReal.toReal_add hUifin (hfin _)] at h3
        have h4 := hFle (α ((k : ℕ) + 1) - 1) (α ((k : ℕ) + 1)) (by linarith)
        change F (α ((k : ℕ) + 1) - 1) ≤ (volume (Ui k)).toReal + F (α k) at h3
        rw [← ENNReal.ofReal_toReal hUifin]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hFa1] at h4
        rw [hFa0] at h3
        push_cast at h4
        have hring : ((k : ℝ) + 1) * Mvol / 2 = k * Mvol / 2 + Mvol / 2 := by ring
        linarith
      have hbox : univ.pi Ui ⊆ {z : Fin 2 → ℝ | (∀ i, z i ∈ {y : ℝ | (x, y) ∈ S}) ∧
          ∀ i j : Fin 2, i < j → z i + (((j : ℕ) : ℝ) - (i : ℕ)) * 1 ≤ z j} := by
        intro z hz
        have hz' : ∀ k, z k ∈ Ui k := fun k => hz k (mem_univ k)
        have hconsec : ∀ i j : Fin 2, (j : ℕ) = i + 1 → z i + 1 ≤ z j := by
          intro i j hij
          have hg1 := (hz' i).2.2
          have hg2 := (hz' j).2.1
          rw [hij] at hg2
          linarith
        have hchain : ∀ i j : Fin 2, i < j →
            z i + (((j : ℕ) : ℝ) - (i : ℕ)) * 1 ≤ z j := by
          suffices H : ∀ d : ℕ, ∀ i j : Fin 2, (j : ℕ) = i + d → z i + (d : ℝ) * 1 ≤ z j by
            intro i j hij
            have hij' : (i : ℕ) ≤ j := le_of_lt hij
            have hH := H ((j : ℕ) - i) i j (by omega)
            rwa [Nat.cast_sub hij'] at hH
          intro d
          induction d with
          | zero =>
            intro i j hij
            have hij2 : i = j := Fin.ext (by omega)
            simp [hij2]
          | succ d ih =>
            intro i j hij
            have hlt : (i : ℕ) + d < 2 := by omega
            have hh1 := ih i ⟨i + d, hlt⟩ rfl
            have hh2 := hconsec ⟨i + d, hlt⟩ j (by simp only; omega)
            push_cast
            linarith
        exact ⟨fun i => (hz' i).1, hchain⟩
      calc ENNReal.ofReal (Mvol / 2 - 1) ^ 2
          = ∏ _k : Fin 2, ENNReal.ofReal (Mvol / 2 - 1) := by simp
        _ ≤ ∏ k, volume (Ui k) := Finset.prod_le_prod fun k _ => hUi k
        _ = volume (univ.pi Ui) := (volume_pi_pi Ui).symm
        _ ≤ _ := measure_mono hbox
    have hset : (fun z => (x, z)) ⁻¹' W =
        {z : Fin 2 → ℝ | (∀ i, z i ∈ {y : ℝ | (x, y) ∈ S}) ∧
          ∀ i j : Fin 2, i < j → z i + (((j : ℕ) : ℝ) - (i : ℕ)) * 1 ≤ z j} := by
      ext z
      simp [hW_def]
    rw [hset]
    simpa [hm_def] using hvol
  have hW_le : volume W ≤ ENNReal.ofReal s * ENNReal.ofReal n ^ 2 := by
    rw [Measure.volume_eq_prod ℝ (Fin 2 → ℝ), Measure.prod_apply_symm hWm]
    have hbox : MeasurableSet (Set.univ.pi fun _ : Fin 2 => Icc 0 n) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Icc
    calc ∫⁻ z, volume ((fun x => (x, z)) ⁻¹' W)
        ≤ ∫⁻ z, (Set.univ.pi fun _ : Fin 2 => Icc 0 n).indicator
            (fun _ => ENNReal.ofReal s) z := lintegral_mono fun z => ?_
      _ = ENNReal.ofReal s * volume (Set.univ.pi fun _ : Fin 2 => Icc 0 n) :=
          lintegral_indicator_const hbox _
      _ = ENNReal.ofReal s * ENNReal.ofReal n ^ 2 := by
          rw [volume_pi_pi]
          simp [Real.volume_Icc]
    by_cases hz : z ∈ Set.univ.pi fun _ : Fin 2 => Icc 0 n
    · rw [Set.indicator_of_mem hz]
      by_cases hgap : ∀ i j : Fin 2, i < j →
          z i + (((j : ℕ) : ℝ) - (i : ℕ)) * 1 ≤ z j
      · have hslice : (fun x => (x, z)) ⁻¹' W = {x : ℝ | ∀ i, (x, z i) ∈ S} := by
          ext x
          simp only [Set.mem_preimage, hW_def, Set.mem_ofPred_eq]
          constructor
          · intro h
            exact h.1
          · intro h
            exact ⟨h, hgap⟩
        rw [hslice]
        by_contra hlt
        rw [not_le] at hlt
        have hUopen : IsOpen {x : ℝ | ∀ i, (x, z i) ∈ S} := by
          have h0 : IsOpen {x : ℝ | (x, z 0) ∈ S} :=
            hS.preimage (by fun_prop)
          have h1 : IsOpen {x : ℝ | (x, z 1) ∈ S} :=
            hS.preimage (by fun_prop)
          have heq : {x : ℝ | ∀ i, (x, z i) ∈ S} =
              {x : ℝ | (x, z 0) ∈ S} ∩ {x : ℝ | (x, z 1) ∈ S} := by
            ext x
            simp [Fin.forall_fin_two]
          rw [heq]
          exact h0.inter h1
        have hUsub : {x : ℝ | ∀ i, (x, z i) ∈ S} ⊆ Icc 0 n := by
          intro x hx
          have hx0 : (x, z 0) ∈ S := hx 0
          exact (hmem hx0).1
        -- The strip over the slice contains the segment `Icc 0 s ×ˢ {0}`: otherwise
        -- `volume_section_le_of_segment_free` would bound its section at `n / 2`,
        -- which is the slice, by `s`, against `hlt`.
        have hTopen : IsOpen ({x : ℝ | ∀ i, (x, z i) ∈ S} ×ˢ Ioo 0 n) :=
          hUopen.prod isOpen_Ioo
        have hTsub : {x : ℝ | ∀ i, (x, z i) ∈ S} ×ˢ Ioo 0 n ⊆ Icc 0 n ×ˢ Icc 0 n :=
          Set.prod_mono hUsub Set.Ioo_subset_Icc_self
        have hmem_seg : ∀ x : ℝ, x ∈ Icc 0 s →
            (x, (0 : ℝ)) ∈ Set.Icc 0 (0 + s) ×ˢ ({0} : Set ℝ) := fun x hx =>
          ⟨⟨hx.1, by linarith [hx.2]⟩, rfl⟩
        have hcontains : PointSetContainsPattern
            ({x : ℝ | ∀ i, (x, z i) ∈ S} ×ˢ Ioo 0 n)
            (Set.Icc 0 (0 + s) ×ˢ ({0} : Set ℝ)) := by
          by_contra hfree'
          have hn2mem : n / 2 ∈ Ioo (0 : ℝ) n := ⟨by linarith, by linarith⟩
          have hsec := volume_section_le_of_segment_free hs hTopen hTsub hfree'
            (n / 2) ⟨hn2mem.1.le, hn2mem.2.le⟩
          have hsecU : {x : ℝ | (x, n / 2) ∈
              {x : ℝ | ∀ i, (x, z i) ∈ S} ×ˢ Ioo 0 n} =
              {x : ℝ | ∀ i, (x, z i) ∈ S} := by
            ext x
            constructor
            · intro h
              exact (Set.mem_prod.mp h).1
            · intro h
              exact Set.mk_mem_prod h hn2mem
          rw [hsecU] at hsec
          exact absurd hsec (not_le.mpr hlt)
        obtain ⟨g, _, hgX, _, hgmem⟩ := hcontains
        have hgmap : MapsTo g (Icc 0 s) {x : ℝ | ∀ i, (x, z i) ∈ S} := by
          intro x hx
          have hmem' := hgmem (x, 0) (hmem_seg x hx)
          exact (Set.mem_prod.mp hmem').1
        have hg : ∀ x ∈ Icc 0 s, ∀ x' ∈ Icc 0 s, x' < x → x - x' ≤ g x - g x' := by
          intro x hx x' hx' hlt2
          exact hgX (x, 0) (hmem_seg x hx) (x', 0) (hmem_seg x' hx') hlt2
        have h01 : (0 : Fin 2) < 1 := by decide
        have hgap01 := hgap 0 1 h01
        norm_num at hgap01
        have hz01 : (1 : ℝ) ≤ z 1 - z 0 := by linarith
        let fY : ℝ → ℝ := fun y => z 0 + y * (z 1 - z 0)
        have hfY0 : fY 0 = z 0 := by
          change z 0 + (0 : ℝ) * (z 1 - z 0) = z 0
          ring
        have hfY1 : fY 1 = z 1 := by
          change z 0 + (1 : ℝ) * (z 1 - z 0) = z 1
          ring
        apply hfree
        refine ⟨g, fY, ?_, ?_, ?_⟩
        · intro p hp q hq hlt2
          have hp1 : p.1 ∈ Icc 0 s := (Set.mem_prod.mp hp).1
          have hq1 : q.1 ∈ Icc 0 s := (Set.mem_prod.mp hq).1
          exact hg p.1 hp1 q.1 hq1 hlt2
        · intro p hp q hq hlt2
          have hp2 : p.2 ∈ ({0, 1} : Set ℝ) := (Set.mem_prod.mp hp).2
          have hq2 : q.2 ∈ ({0, 1} : Set ℝ) := (Set.mem_prod.mp hq).2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp2 hq2
          rcases hp2 with hp_eq0 | hp_eq1 <;> rcases hq2 with hq_eq0 | hq_eq1
          · rw [hp_eq0, hq_eq0] at hlt2
            linarith
          · rw [hp_eq0, hq_eq1] at hlt2
            linarith
          · rw [hp_eq1, hq_eq0]
            rw [hfY1, hfY0]
            linarith [hz01]
          · rw [hp_eq1, hq_eq1] at hlt2
            linarith
        · intro p hp
          have hp1 : p.1 ∈ Icc 0 s := (Set.mem_prod.mp hp).1
          have hp2 : p.2 ∈ ({0, 1} : Set ℝ) := (Set.mem_prod.mp hp).2
          have hgmem : g p.1 ∈ {x : ℝ | ∀ i, (x, z i) ∈ S} := hgmap hp1
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp2
          rcases hp2 with hp_eq0 | hp_eq1
          · rw [hp_eq0, hfY0]
            exact hgmem 0
          · rw [hp_eq1, hfY1]
            exact hgmem 1
      · have : (fun x => (x, z)) ⁻¹' W = ∅ :=
          eq_empty_of_forall_notMem fun x hx => by
          have hxW : (∀ i, (x, z i) ∈ S) ∧
              ∀ i j : Fin 2, i < j → z i + (((j : ℕ) : ℝ) - (i : ℕ)) * 1 ≤ z j := by
            simpa [hW_def] using hx
          exact hgap hxW.2
        simp [this]
    · rw [Set.indicator_of_notMem hz]
      have : (fun x => (x, z)) ⁻¹' W = ∅ := eq_empty_of_forall_notMem fun x hx => by
        have hxW : (x, z) ∈ W := hx
        simp only [hW_def, Set.mem_ofPred_eq] at hxW
        exact hz fun i _ => (hmem (hxW.1 i)).2
      simp [this]
  set A : Set ℝ := Icc 0 n with hA_def
  have hvolA : volume A = ENNReal.ofReal n := by
    rw [Real.volume_Icc, sub_zero]
  set h : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal ((m x).toReal / 2 - 1) with hh_def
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
      eq_empty_of_forall_notMem fun y hy => hxA (hmem hy).1
    exact hx (by simp [hm_def, this])
  have hm_le : ∀ x, m x ≤ 2 * (h x + ENNReal.ofReal 1) := by
    intro x
    have hfin : m x ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hm_fin x)
    have hhfin : h x ≠ ∞ := ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal hhfin,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hh_def, ENNReal.toReal_ofReal']
    calc (m x).toReal = 2 * ((m x).toReal / 2 - 1 + 1) := by ring
      _ ≤ 2 * (max ((m x).toReal / 2 - 1) 0 + 1) := by gcongr; exact le_max_left _ _
  have hint1 : ∫⁻ x, m x ≤ 2 * ((∫⁻ x in A, h x) + ENNReal.ofReal 1 * ENNReal.ofReal n) := by
    rw [← setLIntegral_eq_of_support_subset hm_supp]
    calc ∫⁻ x in A, m x ≤ ∫⁻ x in A, 2 * (h x + ENNReal.ofReal 1) :=
          lintegral_mono fun x => hm_le x
      _ = 2 * ((∫⁻ x in A, h x) + ENNReal.ofReal 1 * ENNReal.ofReal n) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right _ measurable_const,
          setLIntegral_const, hvolA]
  have hq : (2 : ℝ).HolderConjugate (Real.conjExponent 2) :=
    Real.HolderConjugate.conjExponent (by norm_num)
  have hq2 : Real.conjExponent 2 = 2 := by unfold Real.conjExponent; norm_num
  rw [hq2] at hq
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict A) hq
    hmeas_h.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul] at hHolder
  have hY : ∫⁻ x in A, h x ^ (2 : ℝ) ≤ ENNReal.ofReal (s * n ^ 2) := by
    calc ∫⁻ x in A, h x ^ (2 : ℝ) ≤ ∫⁻ x, h x ^ (2 : ℝ) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ x, h x ^ 2 := by simp_rw [ENNReal.rpow_two]
      _ ≤ volume W := hW_ge
      _ ≤ ENNReal.ofReal s * ENNReal.ofReal n ^ 2 := hW_le
      _ = ENNReal.ofReal (s * n ^ 2) := by
        rw [← ENNReal.ofReal_pow hn0.le, ← ENNReal.ofReal_mul hs]
  have hX : ∫⁻ x in A, h x ≤ ENNReal.ofReal ((s * n ^ 2) ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ)) := by
    refine hHolder.trans ?_
    rw [hvolA, ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    gcongr
  have hfinal :
      volume S ≤
        ENNReal.ofReal (2 * ((s * n ^ 2) ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ) + 1 * n)) := by
    rw [hvolS]
    refine hint1.trans ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_one]
    gcongr
  have hreal : volume.real S ≤ 2 * ((s * n ^ 2) ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ) + 1 * n) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hfinal
  have hB : (s * n ^ 2) ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ) = s ^ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow hs (by positivity)]
    have h1 : (n ^ 2 : ℝ) ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ) = n ^ (3 / 2 : ℝ) := by
      have heq : (n ^ 2 : ℝ) = n ^ (2 : ℝ) := (Real.rpow_two n).symm
      rw [heq, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
      congr 1
      ring
    calc s ^ (1 / 2 : ℝ) * (n ^ 2) ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ)
        = s ^ (1 / 2 : ℝ) * ((n ^ 2) ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ)) := by ring
      _ = s ^ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ) := by rw [h1]
  rw [hB] at hreal
  calc volume.real S ≤ 2 * (s ^ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ) + 1 * n) := hreal
    _ = 2 * s ^ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ) + 2 * n := by ring

private theorem subset_two_row (s : ℝ → ℝ) (Q : ℝ → Set (ℝ × ℝ))
    (hmin : ∀ n, IsLeast (Prod.fst '' Q n) 0)
    (hmax : ∀ n, IsGreatest (Prod.fst '' Q n) (s n))
    (hy : ∀ n, ∀ p ∈ Q n, p.2 = 0 ∨ p.2 = 1) (n : ℝ) :
    Q n ⊆ Set.Icc 0 (s n) ×ˢ ({0, 1} : Set ℝ) := by
  intro p hp
  have hfst : p.1 ∈ Prod.fst '' Q n := Set.mem_image_of_mem _ hp
  have h0 : 0 ≤ p.1 := (hmin n).2 hfst
  have h1 : p.1 ≤ s n := (hmax n).2 hfst
  have hy' := hy n p hp
  simp only [Set.mem_prod, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨⟨h0, h1⟩, hy'⟩

private theorem contains_of_subset {P Qp : Set (ℝ × ℝ)} (h : Qp ⊆ P) :
    PointSetContainsPattern P Qp := by
  refine ⟨id, id, ?_, ?_, ?_⟩
  · intro p _ q _ _
    simp
  · intro p _ q _ _
    simp
  · intro p hp
    simpa using h hp

/-- **Two-row patterns of growing width.** For each real $n$ let $Q_n \subseteq \mathbb{R}^2$
be a set all of whose points have $y$-coordinate $0$ or $1$, whose least $x$-coordinate is $0$
and whose greatest $x$-coordinate is $s(n)$. Then the following are equivalent: for every
$\varepsilon > 0$, $\operatorname{opx}(n, Q_n) \ge n^{2 - \varepsilon}$ for all sufficiently large
real $n$; and for every $\varepsilon > 0$, $s(n) \ge n^{1 - \varepsilon}$ for all sufficiently
large real $n$.

In asymptotic notation: $\operatorname{opx}(n, Q_n) = \Omega(n^{2 - o(1)})$ if and only if
$s(n) = \Omega(n^{1 - o(1)})$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1,
Proposition 6.4 (`integers-2024-A1-prop-6-4`). -/
public theorem opx_two_row_growing_iff (s : ℝ → ℝ) (Q : ℝ → Set (ℝ × ℝ))
    (hmin : ∀ n, IsLeast (Prod.fst '' Q n) 0) (hmax : ∀ n, IsGreatest (Prod.fst '' Q n) (s n))
    (hy : ∀ n, ∀ p ∈ Q n, p.2 = 0 ∨ p.2 = 1) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, n ^ (2 - ε) ≤ opx n (Q n)) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, n ^ (1 - ε) ≤ s n
    := by
  constructor
  · intro hopx ε hε
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    have hfreq_s : ∃ᶠ n in Filter.atTop, s n < n ^ (1 - ε) := by
      refine hcon.mono fun n hn => ?_
      exact lt_of_not_ge hn
    have hub : ∀ᶠ n in Filter.atTop,
        opx n (Q n) ≤ 2 * (s n) ^ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ) + 2 * n := by
      refine (Filter.eventually_ge_atTop 1).mono fun n hn1 => ?_
      have hs0 : 0 ≤ s n := nonneg_of_isLeast_isGreatest s Q hmin hmax n
      have hsub := subset_two_row s Q hmin hmax hy n
      have hcont := contains_of_subset hsub
      have hmono : opx n (Q n) ≤ opx n (Set.Icc 0 (s n) ×ˢ ({0, 1} : Set ℝ)) :=
        opx_mono_of_containsPattern n hcont
      have hnonneg : 0 ≤ 2 * (s n) ^ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ) + 2 * n := by
        have h1 : 0 ≤ (s n) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hs0 _
        have h2 : 0 ≤ n ^ (3 / 2 : ℝ) := Real.rpow_nonneg (le_trans zero_le_one hn1) _
        have h3 : 0 ≤ 2 * (s n) ^ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ) := by positivity
        have h4 : 0 ≤ 2 * n := by linarith
        linarith
      have hPle : opx n (Set.Icc 0 (s n) ×ˢ ({0, 1} : Set ℝ)) ≤
          2 * (s n) ^ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ) + 2 * n := by
        refine (opx_le_iff hnonneg).2 fun S hS hSn hfree => ?_
        exact volume_le_of_two_row_free hs0 hn1 hS hSn hfree
      exact hmono.trans hPle
    set ε1 : ℝ := min ε 1 / 4 with hε1
    have hε1pos : 0 < ε1 := by
      have hminpos : 0 < min ε 1 := lt_min hε zero_lt_one
      simp [hε1]
      linarith
    have hε1le : ε1 ≤ ε / 4 := by
      simp [hε1]
      have : min ε 1 ≤ ε := min_le_left _ _
      linarith
    have hε1lt1 : ε1 < 1 := by
      simp [hε1]
      have : min ε 1 ≤ 1 := min_le_right _ _
      linarith
    have hfreq_lt : ∃ᶠ n in Filter.atTop,
        opx n (Q n) < 2 * n ^ (2 - ε / 2) + 2 * n := by
      have h1 : ∃ᶠ n in Filter.atTop,
          (opx n (Q n) ≤ 2 * (s n) ^ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ) + 2 * n) ∧
          s n < n ^ (1 - ε) ∧ 1 ≤ n := by
        have hfreq_s1 := hfreq_s.and_eventually hub
        have hfreq_s2 := hfreq_s1.and_eventually (Filter.eventually_ge_atTop 1)
        refine hfreq_s2.mono fun n hn => ?_
        obtain ⟨⟨hslt, hub_le⟩, hn1⟩ := hn
        exact ⟨hub_le, hslt, hn1⟩
      refine h1.mono fun n hn => ?_
      obtain ⟨hub_le, hslt, hn1⟩ := hn
      have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn1
      have hn0le : 0 ≤ n := hn0.le
      have hs0 : 0 ≤ s n := nonneg_of_isLeast_isGreatest s Q hmin hmax n
      have hrpow_lt : (s n) ^ (1 / 2 : ℝ) < (n ^ (1 - ε)) ^ (1 / 2 : ℝ) :=
        Real.rpow_lt_rpow hs0 hslt (by norm_num)
      have hmul_lt : 2 * (s n) ^ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ) <
          2 * (n ^ (1 - ε)) ^ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ) := by
        have hpos : 0 < n ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn0 _
        gcongr
      have hrw : (n ^ (1 - ε)) ^ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ) = n ^ (2 - ε / 2) := by
        have h1 : (n ^ (1 - ε)) ^ (1 / 2 : ℝ) = n ^ ((1 - ε) * (1 / 2 : ℝ)) := by
          rw [← Real.rpow_mul hn0le]
        rw [h1, ← Real.rpow_add hn0]
        congr 1
        ring
      have h2 : 2 * (n ^ (1 - ε)) ^ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ) + 2 * n =
          2 * n ^ (2 - ε / 2) + 2 * n := by
        have : 2 * (n ^ (1 - ε)) ^ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ) =
            2 * ((n ^ (1 - ε)) ^ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ)) := by ring
        rw [this, hrw]
      have hub_lt : 2 * (s n) ^ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ) + 2 * n <
          2 * n ^ (2 - ε / 2) + 2 * n := by
        rw [← h2]
        gcongr
      exact lt_of_le_of_lt hub_le hub_lt
    have hδ1pos : 0 < ε / 2 - ε1 := by linarith [hε1le, hε]
    have hδ2pos : 0 < 1 - ε1 := by linarith [hε1lt1]
    have hev1 : ∀ᶠ (n : ℝ) in Filter.atTop, (4 : ℝ) < n ^ (ε / 2 - ε1) :=
      (tendsto_rpow_atTop hδ1pos).eventually_gt_atTop 4
    have hev2 : ∀ᶠ (n : ℝ) in Filter.atTop, (4 : ℝ) < n ^ (1 - ε1) :=
      (tendsto_rpow_atTop hδ2pos).eventually_gt_atTop 4
    have hev3 : ∀ᶠ (n : ℝ) in Filter.atTop,
        2 * n ^ (2 - ε / 2) + 2 * n < n ^ (2 - ε1) := by
      refine ((hev1.and hev2).and (Filter.eventually_ge_atTop 1)).mono fun n hn => ?_
      obtain ⟨⟨h4a, h4b⟩, hn1⟩ := hn
      have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn1
      have hApos : 0 < n ^ (2 - ε / 2) := Real.rpow_pos_of_pos hn0 _
      have h4A : 4 * n ^ (2 - ε / 2) < n ^ (2 - ε1) := by
        have hmul : 4 * n ^ (2 - ε / 2) < n ^ (ε / 2 - ε1) * n ^ (2 - ε / 2) :=
          mul_lt_mul_of_pos_right h4a hApos
        have hrw : n ^ (ε / 2 - ε1) * n ^ (2 - ε / 2) = n ^ (2 - ε1) := by
          rw [← Real.rpow_add hn0]
          congr 1
          ring
        rw [hrw] at hmul
        exact hmul
      have h4n : 4 * n < n ^ (2 - ε1) := by
        have hmul : 4 * n < n ^ (1 - ε1) * n := mul_lt_mul_of_pos_right h4b hn0
        have hrw : n ^ (1 - ε1) * n = n ^ (2 - ε1) := by
          have h1 : n ^ (1 - ε1) * n = n ^ (1 - ε1) * n ^ (1 : ℝ) := by
            congr 1
            exact (Real.rpow_one n).symm
          rw [h1, ← Real.rpow_add hn0]
          congr 1
          ring
        rw [hrw] at hmul
        exact hmul
      linarith
    have hfreq_final : ∃ᶠ n in Filter.atTop, opx n (Q n) < n ^ (2 - ε1) := by
      have hcomb := hfreq_lt.and_eventually hev3
      refine hcomb.mono fun n hn => ?_
      obtain ⟨hlt1, hlt2⟩ := hn
      exact hlt1.trans hlt2
    have hev_final : ∀ᶠ n in Filter.atTop, n ^ (2 - ε1) ≤ opx n (Q n) :=
      hopx ε1 hε1pos
    have hcontra : ∀ᶠ n in Filter.atTop, ¬ opx n (Q n) < n ^ (2 - ε1) :=
      hev_final.mono fun n hn => not_lt.mpr hn
    exact hfreq_final hcontra
  · intro hs ε hε
    have hev := (hs ε hε).and (Filter.eventually_ge_atTop 1)
    refine hev.mono fun n hn => ?_
    obtain ⟨hsn, hn1⟩ := hn
    have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn1
    have hnpos : 0 < n ^ (1 - ε) := Real.rpow_pos_of_pos hn0 _
    have hspos : 0 < s n := lt_of_lt_of_le hnpos hsn
    have hs0 : 0 ≤ s n := hspos.le
    obtain ⟨p0, hp0, hp0x⟩ := exists_fst_zero Q hmin n
    obtain ⟨p1, hp1, hp1x⟩ := exists_fst_s s Q hmax n
    set m : ℝ := min (s n) n with hm
    have hm0 : 0 ≤ m := le_min hs0 hn0.le
    have hms : m ≤ s n := min_le_left _ _
    have hmn : m ≤ n := min_le_right _ _
    have hgap : m - 0 ≤ p1.1 - p0.1 := by
      rw [hp0x, hp1x]
      simp only [hm, sub_zero]
      exact min_le_left _ _
    have hlt : p0.1 < p1.1 := by
      rw [hp0x, hp1x]
      exact hspos
    have hS : ∀ r ∈ Set.Ioo 0 m ×ˢ Set.Ioo 0 n, r.1 ∈ Set.Ioo 0 m := by
      intro r hr
      exact (Set.mem_prod.mp hr).1
    have hfree : ¬ PointSetContainsPattern (Set.Ioo 0 m ×ˢ Set.Ioo 0 n) (Q n) :=
      not_pointSetContainsPattern_of_fst_gap hp0 hp1 hlt hgap hS
    have hopen : IsOpen (Set.Ioo 0 m ×ˢ Set.Ioo 0 n) := isOpen_Ioo.prod isOpen_Ioo
    have hsub : Set.Ioo 0 m ×ˢ Set.Ioo 0 n ⊆ Set.Icc 0 n ×ˢ Set.Icc 0 n := by
      apply Set.prod_mono
      · exact Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right hmn)
      · exact Set.Ioo_subset_Icc_self
    have hle : MeasureTheory.volume.real (Set.Ioo 0 m ×ˢ Set.Ioo 0 n) ≤ opx n (Q n) :=
      volume_real_le_opx_of_avoids hopen hsub hfree
    have hvol : MeasureTheory.volume.real (Set.Ioo 0 m ×ˢ Set.Ioo 0 n) = m * n := by
      rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.volume_eq_prod]
      simp [MeasureTheory.Measure.prod_prod, Real.volume_Ioo,
        ← ENNReal.ofReal_mul hm0, ENNReal.toReal_ofReal (mul_nonneg hm0 hn0.le)]
    rw [hvol] at hle
    by_cases hcase : s n ≤ n
    · have hm_eq : m = s n := min_eq_left hcase
      rw [hm_eq] at hle
      have hrw : n ^ (1 - ε) * n = n ^ (2 - ε) := by
        have h1 : n ^ (1 - ε) * n = n ^ (1 - ε) * n ^ (1 : ℝ) := by
          congr 1
          exact (Real.rpow_one n).symm
        rw [h1, ← Real.rpow_add hn0]
        congr 1
        ring
      have hmul : n ^ (1 - ε) * n ≤ s n * n :=
        mul_le_mul_of_nonneg_right hsn hn0.le
      rw [hrw] at hmul
      exact hmul.trans hle
    · have hlt : n < s n := lt_of_not_ge hcase
      have hm_eq : m = n := min_eq_right hlt.le
      rw [hm_eq] at hle
      have h2 : n ^ (2 - ε) ≤ n * n := by
        have hle_exp : (2 - ε) ≤ 2 := by linarith
        have h1 : n ^ (2 - ε) ≤ n ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 hle_exp
        have h2eq : n ^ (2 : ℝ) = n * n := by
          rw [Real.rpow_two, pow_two]
        rw [h2eq] at h1
        exact h1
      exact h2.trans hle

end

end MetaMathlibExt
