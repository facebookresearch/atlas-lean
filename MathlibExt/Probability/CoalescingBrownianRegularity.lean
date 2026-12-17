/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.CoalescingBrownian
import MathlibExt.Probability.BrownianRecurrence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Regularity of proper branch lengths in coalescing Brownian motion

`properLength_regular` concerns elapsed time, not expected time. For measurability, splice
continuous paths at the first contact with a lower label, choosing the least label in a tie.
For finiteness, a new free path almost surely meets the free path of label zero. It can attach
to a different label earlier, but every previously attached path eventually follows label zero.
-/

namespace ProbabilityTheory.CoalescingBrownian

open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal

noncomputable section

section Paths

variable {E : Type*}
variable {n : ℕ}

private abbrev Paths (n : ℕ) (E : Type*) [TopologicalSpace E] := Fin n → C(ℝ≥0, E)

private def raw [TopologicalSpace E] (x : Paths n E) (j : Fin n) (t : ℝ≥0) := x j t

private def contacts (x : Fin n → ℝ≥0 → E) (i : Fin n) := {t : ℝ≥0 | ∃ j < i, x i t = x j t}

private def firstTime (x : Fin n → ℝ≥0 → E) (i : Fin n) := sInf (contacts x i)

private def hits (x : Fin n → ℝ≥0 → E) (i : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun j => j < i ∧ x i (firstTime x i) = x j (firstTime x i)

private lemma hits_mem (x : Fin n → ℝ≥0 → E) (i j : Fin n) : j ∈ hits x i ↔
    j < i ∧ x i (firstTime x i) = x j (firstTime x i) := by classical simp [hits]

private lemma closed_contacts [TopologicalSpace E] [T2Space E] {x : Fin n → ℝ≥0 → E}
    (cx : ∀ j, Continuous (x j)) (i : Fin n) : IsClosed (contacts x i) := by
  have eq : contacts x i = ⋃ j ∈ Finset.Iio i, {t | x i t = x j t} := by
    ext t
    simp [contacts]
  rw [eq]; exact isClosed_biUnion_finset fun j _ ↦ isClosed_eq (cx i) (cx j)

private lemma attach_self (x : Fin n → ℝ≥0 → E) (i : Fin n) (t : ℝ≥0) : attachPath x i i t =
    (if h : (hits x i).Nonempty then
      if firstTime x i ≤ t then x ((hits x i).min' h) t else x i t
    else x i t) := by
  classical
  simp only [attachPath, hits, firstTime, contacts, Function.update_self]
  congr! 3

private lemma attach_other (x : Fin n → ℝ≥0 → E) {i j : Fin n} (ne : j ≠ i) :
    attachPath x i j = x j := by
  classical simp [attachPath, ne]

private lemma cont_attach [TopologicalSpace E] {x : Fin n → ℝ≥0 → E}
    (cx : ∀ k, Continuous (x k)) (i j : Fin n) : Continuous (attachPath x i j) := by
  classical
  by_cases eq : j = i
  · subst j; change Continuous (fun t ↦ attachPath x i i t); simp_rw [attach_self]
    by_cases he : (hits x i).Nonempty
    · simp only [dite_eq_left he]
      apply Continuous.if_le (cx _) (cx i) continuous_const continuous_id
      intro t ht; change firstTime x i = t at ht; subst t
      exact ((hits_mem ..).mp ((hits x i).min'_mem he)).2.symm
    · simpa [he] using cx i
  · rw [attach_other x eq]; exact cx j

-- On the compact time interval [0,T] the contact relation is closed in path and time.
-- Its projection onto the paths is therefore closed, even though an exact collision need
-- not occur at a rational time.
private lemma closed_by [TopologicalSpace E] [T2Space E] (i : Fin n) (T : ℝ≥0) :
    IsClosed {x : Paths n E | ∃ t ≤ T, t ∈ contacts (raw x) i} := by
  let : CompactSpace (Iic T) := isCompact_iff_compactSpace.mp (Icc_bot (a := T) ▸ isCompact_Icc)
  let F (j : Fin n) := {p : Paths n E × Iic T | p.1 i p.2.val = p.1 j p.2.val}
  have cl (j : Fin n) : IsClosed (F j) := by
    apply isClosed_eq <;> fun_prop
  let S := ⋃ j ∈ Finset.Iio i, F j
  have eq : {x : Paths n E | ∃ t ≤ T, t ∈ contacts (raw x) i} = Prod.fst '' S := by
    ext x; constructor
    · rintro ⟨t, ht, j, hj, h⟩
      exact ⟨(x, ⟨t, ht⟩), mem_iUnion₂.mpr ⟨j, Finset.mem_Iio.mpr hj, h⟩, rfl⟩
    · rintro ⟨⟨y, t⟩, h, rfl⟩; obtain ⟨j, hj, e⟩ := mem_iUnion₂.mp h
      exact ⟨_, t.property, j, Finset.mem_Iio.mp hj, e⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_biUnion_finset fun j _ ↦ cl j)

variable [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma mfirst (i : Fin n) : Measurable (fun x : Paths n E ↦ firstTime (raw x) i) := by
  have exists_m : MeasurableSet {x : Paths n E | (contacts (raw x) i).Nonempty} := by
    have eq : {x : Paths n E | (contacts (raw x) i).Nonempty} = ⋃ N : ℕ,
      {x | ∃ t ≤ (N : ℝ≥0), t ∈ contacts (raw x) i} := by
      ext x; constructor
      · rintro ⟨t, ht⟩
        obtain ⟨N, hN⟩ := exists_nat_ge t
        exact mem_iUnion.mpr ⟨N, t, hN, ht⟩
      · intro h; obtain ⟨N, t, _, ht⟩ := mem_iUnion.mp h; exact ⟨t, ht⟩
    rw [eq]; exact MeasurableSet.iUnion fun N ↦ (closed_by i N).measurableSet
  apply measurable_of_Iic; intro T
  have eq : (fun x : Paths n E ↦ firstTime (raw x) i) ⁻¹' Iic T =
    {x | ∃ t ≤ T, t ∈ contacts (raw x) i} ∪ {x | (contacts (raw x) i).Nonempty}ᶜ := by
    ext x; by_cases h : (contacts (raw x) i).Nonempty
    · have closed := closed_contacts (fun j ↦ (x j).continuous) i
      have least := closed.isLeast_csInf h (OrderBot.bddBelow _)
      change sInf (contacts (raw x) i) ≤ T ↔ _; constructor
      · intro le; exact Or.inl ⟨_, le, least.1⟩
      · rintro (⟨t, le, ht⟩ | no)
        · exact (least.2 ht).trans le
        · exact (no h).elim
    · simp [firstTime, Set.not_nonempty_iff_eq_empty.mp h]
  rw [eq]; exact (closed_by i T).measurableSet.union exists_m.compl

private def spliced (i : Fin n) (x : Paths n E) : Paths n E :=
  fun j ↦ ⟨attachPath (raw x) i j, cont_attach (fun k ↦ (x k).continuous) i j⟩

private lemma msplice (i : Fin n) : Measurable (spliced i : Paths n E → Paths n E) := by
  classical
  have ev (j : Fin n) : Measurable (fun x : Paths n E ↦ raw x j (firstTime (raw x) i)) :=
    continuous_eval.measurable.comp ((measurable_pi_apply j).prodMk (mfirst i))
  have fiber (K : Finset (Fin n)) : MeasurableSet {x : Paths n E | hits (raw x) i = K} := by
    have eq : {x : Paths n E | hits (raw x) i = K} = ⋂ j : Fin n,
      {x | (j < i ∧ raw x i (firstTime (raw x) i) = raw x j (firstTime (raw x) i)) ↔ j ∈ K} := by
      ext x; simp only [mem_ofPred_eq, mem_iInter, Finset.ext_iff, hits_mem]
    rw [eq]; apply MeasurableSet.iInter; intro j
    by_cases lt : j < i
    · by_cases hj : j ∈ K
      · simpa only [lt, hj, true_and, iff_true] using measurableSet_eq_fun (ev i) (ev j)
      · simp only [lt, hj, true_and, iff_false]
        exact (measurableSet_eq_fun (ev i) (ev j)).compl
    · by_cases hj : j ∈ K <;> simp [lt, hj]
  apply Measurable.of_eval
  intro j
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have mt (k : Fin n) : Measurable (fun x : Paths n E ↦ raw x k t) :=
    (ContinuousMap.measurable_eval t).comp (measurable_pi_apply k)
  by_cases e : j = i
  · subst j; intro B hB
    let Evt (K : Finset (Fin n)) := {x : Paths n E | hits (raw x) i = K} ∩
      (fun x : Paths n E ↦ if h : K.Nonempty then
        if firstTime (raw x) i ≤ t then raw x (K.min' h) t else raw x i t
      else raw x i t) ⁻¹' B
    have eq : (fun x : Paths n E ↦ spliced i x i t) ⁻¹' B = ⋃ K, Evt K := by
      ext x; change attachPath (raw x) i i t ∈ B ↔ _; rw [attach_self]; constructor
      · intro h; exact mem_iUnion.mpr ⟨_, rfl, h⟩
      · intro h
        obtain ⟨K, e, h⟩ := mem_iUnion.mp h
        change hits (raw x) i = K at e
        subst K
        exact h
    rw [eq]; apply MeasurableSet.iUnion; intro K; apply (fiber K).inter
    apply MeasurableSet.preimage hB; by_cases he : K.Nonempty
    · simp only [dite_eq_left he]
      exact Measurable.ite (measurableSet_le (mfirst i) measurable_const) (mt _) (mt _)
    · simpa [he] using mt i
  · simpa only [spliced, ContinuousMap.coe_mk, attach_other _ e] using mt j

private def finished (l : List (Fin n)) (x : Paths n E) :=
  l.foldl (fun y i ↦ spliced i y) x

private lemma mfinished (l : List (Fin n)) : Measurable (finished l : Paths n E → Paths n E) := by
  induction l with
  | nil => exact measurable_id
  | cons i l ih => exact ih.comp (msplice i)

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private lemma raw_finished (l : List (Fin n)) (x : Paths n E) :
    raw (finished l x) = l.foldl attachPath (raw x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => exact ih (spliced i x)

private lemma moccupation (A : Finset (Fin n)) : Measurable (fun x : Paths n E ↦
    occupation (raw x) A) := by
  let v (j : Fin n) (p : Paths n E × ℝ) := raw p.1 j p.2.toNNReal
  have mv (j : Fin n) : Measurable (v j) := continuous_eval.measurable.comp
    (((measurable_pi_apply j).comp measurable_fst).prodMk (continuous_real_toNNReal.measurable.comp
      measurable_snd))
  let D := {p : Paths n E × ℝ | 0 ≤ p.2 ∧ IsBlock (fun j ↦ v j p) A}
  have mD : MeasurableSet D := by
    change MeasurableSet ({p : Paths n E × ℝ | 0 ≤ p.2} ∩ {p | IsBlock (fun j ↦ v j p) A})
    refine (measurableSet_le measurable_const measurable_snd).inter ?_
    change MeasurableSet {p | ∃ i ∈ A, ∀ j, v j p = v i p ↔ j ∈ A}
    simp only [ofPred_exists, ofPred_and, ofPred_forall]
    apply MeasurableSet.iUnion
    intro i
    by_cases hi : i ∈ A
    · simp only [hi, ofPred_true, univ_inter]; apply MeasurableSet.iInter; intro j
      by_cases hj : j ∈ A
      · simpa only [hj, iff_true] using measurableSet_eq_fun (mv j) (mv i)
      · simp only [hj, iff_false]; exact (measurableSet_eq_fun (mv j) (mv i)).compl
    · simp [hi]
  exact measurable_measure_prodMk_left (ν := volume) mD

end Paths

-- Modify on one null set, not a different one at each time. Continuity extends
-- measurability from a countable dense set of evaluations to every evaluation.
private lemma driver_version {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∃ Y : Ω → C(ℝ≥0, ℝ), Measurable Y ∧ ∀ᵐ ω ∂P, ∀ t, Y ω t = B t ω := by
  classical
  let d := TopologicalSpace.denseSeq ℝ≥0
  have hm k := (hB.aemeasurable (d k)).ae_eq_mk
  obtain ⟨S, hs, ms, good⟩ := (hB.cont.and (ae_all_iff.mpr hm)).exists_measurable_mem
  let Y (ω : Ω) : C(ℝ≥0, ℝ) := if h : ω ∈ S then ⟨fun t ↦ B t ω, (good ω h).1⟩ else 0
  refine ⟨Y, ContinuousMap.measurable_iff_eval.mpr (fun t ↦ ?_),
    (show ∀ᵐ ω ∂P, ω ∈ S from hs).mono (fun ω h t ↦ by simp [Y, h])⟩
  have md (k : ℕ) : Measurable (fun ω ↦ Y ω (d k)) := by
    have eq : (fun ω ↦ Y ω (d k)) = S.indicator ((hB.aemeasurable (d k)).mk (B (d k))) := by
      funext ω; by_cases h : ω ∈ S
      · simpa only [Y, dite_eq_left h, ContinuousMap.coe_mk,
          indicator_of_mem h] using (good ω h).2 k
      · simp [Y, h]
    rw [eq]; exact (hB.aemeasurable (d k)).measurable_mk.indicator ms
  obtain ⟨u, hu, lim⟩ := mem_closure_iff_seq_limit.mp (TopologicalSpace.denseRange_denseSeq ℝ≥0 t)
  choose k hk using hu
  exact measurable_of_tendsto_metrizable (f := fun l ω ↦ Y ω (u l)) (fun l ↦ hk l ▸ md (k l))
    (tendsto_pi_nhds.mpr fun ω ↦ (Y ω).continuous.continuousAt.tendsto.comp lim)

private lemma projected_meas {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {n : ℕ} (D : Drivers n P) (f : ℝ → E) (hf : Continuous f) (A : Finset (Fin n)) :
    AEMeasurable (fun ω ↦ occupation
      (coalesce (fun i t ↦ f (((i.val : ℝ) + 1) / n + D.noise i t ω))) A) P := by
  choose Y mY hY using fun i ↦ driver_version (D.brownian i)
  let p (ω : Ω) (i : Fin n) : C(ℝ≥0, E) := ⟨fun t ↦ f (((i.val : ℝ) + 1) / n + Y i ω t),
    hf.comp (continuous_const.add (Y i ω).continuous)⟩
  have mp : Measurable p := Measurable.of_eval fun i ↦
    ContinuousMap.measurable_iff_eval.mpr fun t ↦
      hf.measurable.comp (measurable_const.add ((ContinuousMap.measurable_eval t).comp (mY i)))
  apply ((moccupation A).comp ((mfinished (List.finRange n)).comp mp)).aemeasurable.congr
  filter_upwards [ae_all_iff.mpr hY] with ω eq
  change occupation (raw (finished (List.finRange n) (p ω))) A = _
  rw [raw_finished]
  unfold coalesce
  congr 2
  funext i t
  change f (_ + Y i ω t) = _
  rw [eq]

/-! ### All particles eventually follow the lowest label -/

section Merge

variable {n : ℕ} {E : Type*}

private def partialRow (x : Fin n → ℝ≥0 → E) (k : ℕ) (hk : k ≤ n) :=
  (List.ofFn (fun j : Fin k ↦ Fin.castLE hk j)).foldl attachPath x

private lemma prefix_succ (x : Fin n → ℝ≥0 → E) (k : ℕ) (hk : k < n) :
    partialRow x (k + 1) hk = attachPath (partialRow x k hk.le) ⟨k, hk⟩ := by
  unfold partialRow
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
  rfl

private lemma prefix_all (x : Fin n → ℝ≥0 → E) : partialRow x n le_rfl = coalesce x := by
  simp [partialRow, coalesce, List.finRange, Fin.castLE]

-- Process labels in order. Keep the root unchanged, leave the untouched suffix free,
-- and record eventual agreement with the root for every processed label.
private lemma merge_all [TopologicalSpace E] [T2Space E] {x : Fin n → ℝ≥0 → E} (cx : ∀ j,
    Continuous (x j)) (hn : 0 < n)
    (meet : ∀ i, ∃ t, x i t = x ⟨0, hn⟩ t) : ∀ᶠ t in atTop, ∀ j, coalesce x j t = x ⟨0, hn⟩ t := by
  classical
  let z : Fin n := ⟨0, hn⟩
  have inv (k : ℕ) (hk : k ≤ n) :
      (∀ j, Continuous (partialRow x k hk j)) ∧ partialRow x k hk z = x z ∧
      (∀ j : Fin n, k ≤ j.val → partialRow x k hk j = x j) ∧
      ∀ j : Fin n, j.val < k → partialRow x k hk j =ᶠ[atTop] x z := by
    induction k with
    | zero => exact ⟨cx, rfl, fun _ _ ↦ rfl, fun j hj ↦ (Nat.not_lt_zero _ hj).elim⟩
    | succ k ih =>
      let i : Fin n := ⟨k, hk⟩
      let y := partialRow x k (by omega)
      obtain ⟨cy, yz, free, done⟩ := ih (by omega)
      rw [prefix_succ]
      have zi : attachPath y i z = x z := by
        by_cases e : z = i
        · have no : ¬ ∃ t, ∃ j < i, y i t = y j t := by
            rintro ⟨t, j, hj, _⟩
            rw [← e] at hj
            exact (Nat.not_lt_zero _ hj).elim
          rw [attachPath_of_no_contact y i (not_exists.mp no)]; exact yz
        · exact (attach_other y e).trans yz
      have untouched (j : Fin n) (hj : k + 1 ≤ j.val) : attachPath y i j = x j := by
        have ne : j ≠ i := by intro e; subst j; change k + 1 ≤ k at hj; omega
        exact (attach_other y ne).trans (free j (by omega))
      refine ⟨fun j ↦ cont_attach cy i j, zi, untouched, ?_⟩
      intro j hj
      by_cases eq : j = i
      · subst j; by_cases iz : i = z
        · exact Filter.EventuallyEq.of_eq (iz ▸ zi)
        have lt : z < i := by
          apply Fin.lt_def.mpr
          change 0 < k
          by_contra! h
          apply iz
          apply Fin.ext
          change k = 0
          omega
        obtain ⟨u, hu⟩ := meet i
        have nonempty : (contacts y i).Nonempty := ⟨u, z, lt,
          by rw [show y i = x i from free i le_rfl, show y z = x z from yz]; exact hu⟩
        have first := (closed_contacts cy i).isLeast_csInf nonempty (OrderBot.bddBelow _)
        obtain ⟨l, hl, he⟩ := first.1
        have has : (hits y i).Nonempty := ⟨l, (hits_mem ..).mpr ⟨hl, he⟩⟩
        have less := ((hits_mem ..).mp ((hits y i).min'_mem has)).1
        filter_upwards [done _ less, eventually_ge_atTop (firstTime y i)] with t ht hτ
        change attachPath y i i t = _
        rw [attach_self, dite_eq_left has, ite_eq_left hτ]
        exact ht
      · rw [attach_other y eq]
        apply done
        have neq : j.val ≠ k := fun h ↦ eq (Fin.ext h)
        omega
  have all := (inv n le_rfl).2.2.2
  apply Filter.eventually_all.mpr
  intro j
  have H := all j j.isLt
  rw [prefix_all] at H
  exact H

private lemma run_misses (g : Geometry) {n m : ℕ} (hmn : m < n) (i : ℕ) :
    ∃ j : Fin n, j ∉ run g n i m := by
  have hn : 0 < n := by omega
  cases g with
  | line =>
    by_cases h : i = 0
    · subst i; exact ⟨⟨m, hmn⟩, by simp [run]⟩
    · exact ⟨⟨0, hn⟩, by simp [run, h]⟩
  | circle =>
    by_cases hi : i < n
    · cases i with
      | zero =>
        refine ⟨⟨n - 1, by omega⟩, ?_⟩
        simp [run, Nat.mod_eq_of_lt (show n - 1 < n by omega), show m ≤ n - 1 by omega]
      | succ i =>
        refine ⟨⟨i, by omega⟩, ?_⟩
        simp [run, show i + n - (i + 1) = n - 1 by omega,
          Nat.mod_eq_of_lt (show n - 1 < n by omega), show m ≤ n - 1 by omega]
    · exact ⟨⟨0, hn⟩, by simp [run, hi]⟩

private lemma bounded_occupation {x : Fin n → ℝ≥0 → E} {A : Finset (Fin n)}
    (miss : ∃ j, j ∉ A) {y : ℝ≥0 → E} (hall : ∀ᶠ t in atTop, ∀ j, x j t = y t) :
    occupation x A ≠ ∞ := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp hall
  have sub : {t : ℝ | 0 ≤ t ∧ IsBlock (fun j ↦ x j t.toNNReal) A} ⊆ Icc 0 (T : ℝ) := by
    rintro t ⟨ht, i, _, h⟩; refine ⟨ht, ?_⟩; by_contra! le
    have later : T ≤ t.toNNReal := (Real.le_toNNReal_iff_coe_le ht).mpr le.le
    obtain ⟨j, hj⟩ := miss
    exact hj ((h j).mp ((hT _ later j).trans (hT _ later i).symm))
  exact ((measure_mono (μ := volume) sub).trans_lt
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne

end Merge

section Drivers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n : ℕ}

-- Subtract the two independent free drivers and normalize the variance. Their finite-dimensional
-- restrictions are independent Gaussian vectors; their cross-covariances vanish.
private lemma diff_brownian (D : Drivers n P) {i j : Fin n} (ne : i ≠ j) :
    IsBrownianReal (fun t ω ↦ (Real.sqrt 2)⁻¹ * (D.noise i t ω - D.noise j t ω)) P := by
  let U := D.noise i; let V := D.noise j
  have hU : IsBrownianReal U P := D.brownian i
  have hV : IsBrownianReal V P := D.brownian j
  have ind := D.independent.indepFun ne
  have gaussian : IsGaussianProcess (fun t ω ↦ U t ω - V t ω) P := by
    constructor; intro F
    exact iIndepFun.hasGaussianLaw_fun_sub (hU.isGaussianProcess.hasGaussianLaw F)
      (hV.isGaussianProcess.hasGaussianLaw F) (ind.comp (Finset.measurable_restrict F)
        (Finset.measurable_restrict F))
  have z (s t : ℝ≥0) : cov[U s, V t; P] = 0 :=
    (ind.comp (measurable_pi_apply s) (measurable_pi_apply t)).covariance_eq_zero
      (hU.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
        (hV.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  refine ⟨(gaussian.smul (fun _ ↦ (Real.sqrt 2)⁻¹)).isPreBrownianReal_of_covariance ?_ ?_, ?_⟩
  · intro t; change (∫ ω, (Real.sqrt 2)⁻¹ * (U t ω - V t ω) ∂P) = _
    rw [integral_const_mul, integral_sub (hU.integrable_eval _) (hV.integrable_eval _),
      hU.integral_eval, hV.integral_eval]
    ring
  · intro s t le
    change cov[fun ω ↦ (Real.sqrt 2)⁻¹ * (U s ω - V s ω), fun ω ↦
      (Real.sqrt 2)⁻¹ * (U t ω - V t ω); P] = _
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_fun_sub_fun_sub,
      hU.covariance_eval, hV.covariance_eval, z, covariance_comm (X := V s), z, min_eq_left le]
    · have sq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      field_simp
      rw [sq]
      ring
    all_goals first | exact (hU.isGaussianProcess.hasGaussianLaw_eval _).memLp_two |
      exact (hV.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
  · filter_upwards [hU.cont, hV.cont] with ω hu hv
    exact continuous_const.mul (hu.sub hv)

private lemma ae_meet (D : Drivers n P) (hn : 0 < n) :
    ∀ᵐ ω ∂P, ∀ i : Fin n, ∃ t : ℝ≥0,
      ((i.val : ℝ) + 1) / n + D.noise i t ω = ((0 : ℝ) + 1) / n + D.noise ⟨0, hn⟩ t ω := by
  apply ae_all_iff.mpr; intro i; let z : Fin n := ⟨0, hn⟩
  by_cases same : i = z
  · subst i; exact ae_of_all _ fun ω ↦ ⟨0, by simp [z]⟩
  filter_upwards [(diff_brownian D same).ae_exists_eq] with ω h
  obtain ⟨t, ht⟩ := h ((Real.sqrt 2)⁻¹ * (((0 : ℝ) + 1) / n - ((i.val : ℝ) + 1) / n))
  have eq := mul_left_cancel₀ (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num : 0 < (2 : ℝ)))) ht
  exact ⟨t, by change _ + D.noise i t ω = _ + D.noise z t ω; linarith⟩

private lemma projected_finite {E : Type*} [TopologicalSpace E] [T2Space E] (D : Drivers n P) (f :
    ℝ → E) (cf : Continuous f)
    {m : ℕ} (hmn : m < n) (g : Geometry) :
    ∀ᵐ ω ∂P, ∀ i : ℕ, occupation (coalesce (fun j t ↦ f (((j.val :
      ℝ) + 1) / n + D.noise j t ω))) (run g n i m) ≠ ∞ := by
  have hn : 0 < n := by omega
  filter_upwards [ae_all_iff.mpr (fun i ↦ (D.brownian i).cont), ae_meet D hn] with ω cont hit
  let x (j : Fin n) (t : ℝ≥0) := f (((j.val : ℝ) + 1) / n + D.noise j t ω)
  have all := merge_all (x := x) (fun j ↦ cf.comp (continuous_const.add (cont j))) hn
    (fun i ↦ by obtain ⟨t, ht⟩ := hit i; exact ⟨t, by simpa [x] using congrArg f ht⟩)
  exact fun i ↦ bounded_occupation (run_misses g hmn i) all

end Drivers

/-- **Proper run lengths for coalescing Brownian paths.** Start $n$ independent standard
Brownian drivers at equally spaced positions on the line or the unit circle, following
the least earlier label at first contact. For $0<m<n$, the occupation time of each run
of $m$ consecutive labels as a whole block agrees almost everywhere with a measurable
function. Their total is finite almost surely. Brownian marginals alone do not suffice:
using the same driver at two distinct starting positions keeps their separation constant.
Almost-sure finiteness does not imply a finite mean.

Source: Y. Shuai, *The site frequency spectrum for coalescing Brownian motion*,
[arXiv:2308.07533v1](https://arxiv.org/pdf/2308.07533v1), §§1.2–1.3, pp. 2–4,
equations (1)–(4), for the coalescing paths, individual run lengths and their sum. -/
public theorem properLength_regular {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m : ℕ} (D : Drivers n P) (g : Geometry)
    (hm : 0 < m) (hmn : m < n) :
    (∀ i : ℕ, AEMeasurable (D.branchLength g i m) P) ∧
      ∀ᵐ ω ∂P, D.totalLength g m ω ≠ ⊤ := by
  have finish {E : Type} [MetricSpace E] [SecondCountableTopology E]
      [MeasurableSpace E] [BorelSpace E] (f : ℝ → E) (cf : Continuous f) (g : Geometry) :
      let len := fun i ω ↦ occupation
        (coalesce (fun j t ↦ f (((j.val : ℝ) + 1) / n + D.noise j t ω))) (run g n i m)
      (∀ i, AEMeasurable (len i) P) ∧ ∀ᵐ ω ∂P, (∑ i ∈ Finset.range n, len i ω) ≠ ∞ := by
    refine ⟨fun i ↦ projected_meas D f cf _, ?_⟩
    filter_upwards [projected_finite D f cf hmn g] with ω h
    exact ENNReal.sum_ne_top.mpr (fun i _ ↦ h i)
  have lengths (i : ℕ) : D.branchLength g i m = fun ω ↦ occupation
      (coalesce (fun j t ↦ g.project (((j.val : ℝ) + 1) / n + D.noise j t ω))) (run g n i m) := by
    funext ω; simp [Drivers.branchLength, hm, hmn, Drivers.paths, gridPaths]
  simp only [Drivers.totalLength, lengths]
  cases g with
  | line => exact finish (E := ℝ) id continuous_id .line
  | circle => exact finish (E := AddCircle (1 : ℝ)) _ (AddCircle.continuous_mk' 1) .circle

end
end ProbabilityTheory.CoalescingBrownian
