/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.TwoValued

/-!
# Right-sided threshold events on a marked genealogy

A right-sided hit means that no short clock separates the two labels. This criterion is not a
criterion for the sum of the left and right extents. We work with actual exponential clock
probabilities and with the conditional expectation given the other centered count.

Source of the model and the conditional sign convention: S. D. Temple and E. A. Thompson,
*Identity-by-descent segments in large samples* (2025), Sections 2–3,
<https://doi.org/10.1016/j.tpb.2025.06.003>.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open MathlibExt.Biology.PopulationGenetics.Coalescent

namespace Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD

private abbrev Gene (n : ℕ) := (Icc 2 n → ℝ) × RankedHistory n
private abbrev Clock (n : ℕ) := Bool × KingmanBranch n
private abbrev marks (n : ℕ) := Measure.pi fun _ : Clock n => expMeasure 1
private local instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

private theorem exp_tail {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    (expMeasure r).real (Set.Ici x) = Real.exp (-(r * x)) := by
  let _ := isProbabilityMeasure_expMeasure hr
  let _ : NullSingletonClass (expMeasure r) := by unfold expMeasure gammaMeasure; infer_instance
  rw [← measureReal_congr Ioi_ae_eq_Ici, ← Set.compl_Iic, measureReal_compl measurableSet_Iic,
    probReal_univ, ← cdf_eq_real, cdf_expMeasure_eq hr, ite_eq_left hx]
  ring

private def exposure {n : ℕ} (N : ℝ) (g : Gene n) (b : KingmanBranch n) : ℝ :=
  N * (kingmanBranchLength n g.1 b : ℝ)

private theorem right_iff {n : ℕ} {N w : ℝ} (hw : 0 < w) (s : LineagePair n) (ω : Outcome n) :
    hit .right N w s ω = 1 ↔ ∀ b ∈ pairPath ω.1.2 s.val, 0 < exposure N ω.1 b →
      w * exposure N ω.1 b ≤ ω.2 (true, b) := by
  classical
  unfold exposure at *
  simp only [hit, Extent.detects, ite_eq_left_iff, zero_ne_one, imp_false, not_not,
    reach, le_iInf_iff]
  constructor
  · intro h b hb ht
    have he := h b
    rw [ite_eq_left (And.intro hb ht)] at he
    exact (le_div_iff₀ ht).mp ((ENNReal.ofReal_le_ofReal_iff'.mp he).resolve_right hw.not_ge)
  · intro h b
    split
    · rename_i hcut
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hcut.2).mpr (h b hcut.1 hcut.2))
    · exact le_top

private def factorSet {n : ℕ} (N w : ℝ) (g : Gene n) (s : LineagePair n) (j : Clock n) : Set ℝ :=
  if j.1 = true ∧ j.2 ∈ pairPath g.2 s.val ∧ 0 < exposure N g j.2 then
    Set.Ici (w * exposure N g j.2) else Set.univ

private theorem clock_section {n : ℕ} {N w : ℝ} (hw : 0 < w) (s : LineagePair n) (g : Gene n) :
    {u | hit .right N w s (g, u) = 1} = Set.univ.pi (factorSet N w g s) := by
  ext u
  simp only [Set.mem_ofPred_eq, right_iff hw, Set.mem_univ_pi]
  constructor
  · intro h ⟨side, b⟩
    cases side <;> simp only [factorSet, true_and] <;> split <;> simp_all
  · intro h b hb ht
    simpa [factorSet, hb, ht] using h (true, b)

private theorem section_mass {n : ℕ} {N w : ℝ} (hN : 0 < N) (hw : 0 < w)
    (s : LineagePair n) (g : Gene n) :
    (marks n).real {u | hit .right N w s (g, u) = 1} =
      Real.exp (∑ b ∈ pairPath g.2 s.val, -(w * exposure N g b)) := by
  rw [clock_section hw, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have hfactor (side : Bool) (b : KingmanBranch n) :
      ((expMeasure 1) (factorSet N w g s (side, b))).toReal =
        Real.exp (if side = true ∧ b ∈ pairPath g.2 s.val then - (w * exposure N g b) else 0) := by
    have he : 0 ≤ exposure N g b := mul_nonneg hN.le (NNReal.coe_nonneg _)
    change (expMeasure 1).real _ = _
    by_cases hh : side = true ∧ b ∈ pairPath g.2 s.val
    · obtain ⟨rfl, hb⟩ := hh
      rcases he.eq_or_lt with hz | ht
      · simp [factorSet, ← hz, hb]
      · simp [factorSet, hb, ht, exp_tail one_pos (mul_nonneg hw.le ht.le)]
    · have hnot : ¬ (side = true ∧ b ∈ pairPath g.2 s.val ∧ 0 < exposure N g b) :=
        fun h => hh ⟨h.1, h.2.1⟩
      simp [factorSet, hh, hnot]
  rw [Fintype.prod_prod_type]
  simp_rw [hfactor, ← Real.exp_sum]
  congr 1
  simp [Finset.sum_ite_mem]

/-- The exact right-sided marginal on the marked tree (Eq. 5). Integrate the branch clock
rectangle first, then use the exponential coalescence time of the chosen pair. -/
theorem integral_hit_right {n : ℕ} (s : LineagePair n) {N w : ℝ} (hN : 0 < N) (hw : 0 < w) :
    (∫ ω, hit .right N w s ω ∂law n) = (1 + 2 * N * w)⁻¹ := by
  have hs : s.val ∈ samplePairs n := Finset.mem_powersetCard.mpr ⟨subset_univ _, s.property⟩
  have hn : 2 ≤ n := by simpa [s.property] using card_le_univ s.val
  have ht := hasLaw_pairCoalTime_kingmanGenealogyMeasure hn hs
  have hS : MeasurableSet {ω | hit .right N w s ω = 1} :=
    (measurable_hit ..) (measurableSet_singleton 1)
  rw [integral_hit_eq_prob, law, measureReal_def, Measure.prod_apply hS, ← integral_toReal
    (measurable_measure_prodMk_left hS).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
  change (∫ g, (marks n).real {u | hit .right N w s (g, u) = 1} ∂_) = _
  simp_rw [section_mass hN hw]
  have hnonneg : ∀ᵐ g ∂kingmanGenealogyMeasure n, ∀ k : Icc 2 n, 0 ≤ g.1 k :=
    ae_all_iff.mpr fun k => ae_nonneg_of_hasLaw_expMeasure (KingmanTimes.choose_two_pos k.2)
      (((measurePreserving_eval _ k).hasLaw).comp
        (measurePreserving_fst (μ := piMeasure n) (ν := randomJoining n)).hasLaw)
  calc
    _ = ∫ g, Real.exp (-(2 * (N * w) * pairCoalTime g.2 s.val g.1)) ∂kingmanGenealogyMeasure n := by
      apply integral_congr_ae
      filter_upwards [hnonneg] with g hg
      congr 1
      have H := congrArg NNReal.toReal (sum_pairPath_branchLength g.2 hs g.1)
      simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_ofNat] at H
      have hc (k : Icc 2 n) : ((if PairApart g.2 s.val (n - k) then (g.1 k).toNNReal
          else 0 : NNReal) : ℝ) = if PairApart g.2 s.val (n - k) then g.1 k else 0 := by
        split <;> simp [Real.coe_toNNReal _ (hg _)]
      simp_rw [hc] at H
      simp only [exposure, ← mul_assoc, Finset.sum_neg_distrib, ← mul_sum, H, pairCoalTime]
      ring
    _ = ∫ t, Real.exp (-(2 * (N * w) * t)) ∂expMeasure 1 :=
      ht.integral_comp (f := fun t => Real.exp (-(2 * (N * w) * t))) (by fun_prop)
    _ = _ := by simpa [mul_assoc] using integral_pair_survival (mul_nonneg hN.le hw.le)

private theorem sign_excludes_atom {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (i : ι) (p v : ℝ)
    (hm : ∀ j, Measurable (X j)) (hbin : ∀ j u, X j u = 0 ∨ X j u = 1)
    (hp : ∀ j, (∫ u, X j u ∂μ) = p) (hp0 : 0 < p) (hv : 0 < v)
    (hA : 0 < μ.real {u | (∑ j, X j u) - X i u - (Fintype.card ι - 1 : ℝ) * p = v})
    (hzero : ∀ u, (∑ j, X j u) - X i u - (Fintype.card ι - 1 : ℝ) * p = v → X i u = 0) :
    ¬ ConditionalSign μ X := by
  let z := centered μ X i
  let rest := fun u => (∑ j, centered μ X j u) - z u
  let A := rest ⁻¹' {v}
  have hr u : rest u = (∑ j, X j u) - X i u - (Fintype.card ι - 1 : ℝ) * p := by
    simp only [rest, z, centered, hp, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; ring
  have hR : Measurable rest := by dsimp [rest, z, centered]; fun_prop
  have hAm : MeasurableSet[MeasurableSpace.comap rest (borel ℝ)] A :=
    ⟨{v}, measurableSet_singleton v, rfl⟩
  have hAm' := hR.comap_le _ hAm
  have hpos : 0 < μ.real A := by simpa [A, Set.preimage, hr] using hA
  have h2 (j) : MemLp (centered μ X j) 2 μ := by
    apply MemLp.sub _ (memLp_const _)
    exact .of_bound (hm j).aestronglyMeasurable 1 (ae_of_all _ fun u => by
      rcases hbin j u with h | h <;> simp [h])
  have hr2 : MemLp rest 2 μ := ((memLp_finsetSum _ fun j _ => h2 j)).sub (h2 i)
  intro h
  have hnon : 0 ≤
      ∫ u in A, (μ[fun x => z x * rest x | MeasurableSpace.comap rest (borel ℝ)]) u ∂μ :=
    setIntegral_nonneg_of_ae (h i)
  have hle : MeasurableSpace.comap rest (borel ℝ) ≤ ‹MeasurableSpace Ω› := hR.comap_le
  have hInt : Integrable (fun x => z x * rest x) μ := (h2 i).integrable_mul hr2
  rw [setIntegral_condExp hle hInt hAm,
    setIntegral_congr_fun hAm' (g := fun _ => -p * v) (fun u hu => by
      have hu' : rest u = v := hu
      rw [hu', show z u = -p by simp [z, centered, hp, hzero u ((hr u).symm.trans hu')]]),
    setIntegral_const, smul_eq_mul] at hnon
  exact (mul_neg_of_pos_of_neg hpos (mul_neg_of_neg_of_pos (neg_neg_of_pos hp0) hv)).not_ge hnon

/-- A labeled pair carried into a larger genealogy by an injective relabeling. -/
def liftPair {n m : ℕ} (f : Fin n ↪ Fin m) (s : LineagePair n) : LineagePair m :=
  ⟨s.val.map f, (card_map _).trans s.property⟩

private theorem card_cross {n m : ℕ} (f : Fin n ↪ Fin m) (s : LineagePair n)
    (B : Finset (Fin m)) : ((liftPair f s).val ∩ B).card =
      (s.val ∩ univ.filter (fun j => f j ∈ B)).card := by
  classical
  have h : (liftPair f s).val ∩ B = (s.val.filter (fun j => f j ∈ B)).map f := by
    ext j; simp [liftPair]; aesop
  rw [h, card_map]; congr 1; ext; simp

private def hits {n m : ℕ} (f : Fin n ↪ Fin m) (N w : ℝ) (ω : Outcome m) :=
  univ.filter fun s : LineagePair n => hit .right N w (liftPair f s) ω = 1

private theorem sum_hits {n m : ℕ} (f : Fin n ↪ Fin m) (N w : ℝ) (ω : Outcome m) :
    (∑ s, hit .right N w (liftPair f s) ω) = ((hits f N w ω).card : ℝ) := by
  classical
  calc
    _ = ∑ j : LineagePair n, (if hit .right N w (liftPair f j) ω = 1 then (1 : ℝ) else 0) := by
      refine sum_congr rfl fun j _ => ?_
      unfold hit
      split <;> norm_num
    _ = _ := by rw [sum_boole]; rfl

private theorem choose_split (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a.choose 2 + b.choose 2 ≤ (a + b - 1).choose 2 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have H (t : ℕ) : 2 * (t + 1).choose 2 = (t + 1) * t := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
    exact Nat.div_mul_cancel (by rw [mul_comm]; exact (Nat.even_mul_succ_self t).two_dvd)
  have h0 : i.succ + j.succ - 1 = (i + j) + 1 := by omega
  rw [h0]
  have h := H (i + j)
  nlinarith [H i, H j, Nat.zero_le (i * j)]

/-- If any right-sided pair misses, a cut separates two nonempty sets of leaves. Every
surviving pair lies entirely on one side, so at most `(n - 1).choose 2` pairs survive. -/
theorem right_count_le_of_miss {n m : ℕ} (f : Fin n ↪ Fin m) {N w : ℝ} (hw : 0 < w)
    (ω : Outcome m)
    (s : LineagePair n) (hmiss : hit .right N w (liftPair f s) ω ≠ 1) :
    (∑ j, hit .right N w (liftPair f j) ω) ≤ ((n - 1).choose 2 : ℝ) := by
  classical
  rw [sum_hits]; apply Nat.cast_le.mpr
  change ¬ (hit .right N w (liftPair f s) ω = 1) at hmiss
  rw [right_iff hw] at hmiss
  push Not at hmiss
  obtain ⟨b, hb, ht, hshort⟩ := hmiss
  let B := univ.filter fun j => f j ∈ branchBlock ω.1.2 b
  have hsep : (s.val ∩ B).card = 1 := (card_cross f s _).symm.trans ((mem_filter.mp hb).2)
  have hB : 0 < B.card := by
    have := card_le_card (inter_subset_right (s₁ := s.val) (s₂ := B))
    omega
  have hBc : 0 < Bᶜ.card := by
    by_contra! h
    have hz : Bᶜ = ∅ := card_eq_zero.mp (by omega)
    have hu : B = univ := by simpa using congrArg (fun A : Finset (Fin n) => Aᶜ) hz
    rw [hu, inter_univ, s.property] at hsep; omega
  have bound : (hits f N w ω).card ≤ (B.powersetCard 2 ∪ Bᶜ.powersetCard 2).card := by
    refine card_le_card_of_injOn Subtype.val (fun j hj => ?_) (fun _ _ _ _ h => Subtype.ext h)
    have H := (right_iff hw (liftPair f j) ω).mp (mem_filter.mp hj).2
    have Hnot : (j.val ∩ B).card ≠ 1 := fun he =>
      hshort.not_ge (H b (mem_filter.mpr ⟨mem_univ _, (card_cross f j _).trans he⟩) ht)
    obtain ⟨x, y, hxy, hjxy⟩ := Finset.card_eq_two.mp j.property
    rw [hjxy] at Hnot ⊢
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;>
      simp_all [Finset.mem_powersetCard, Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem,
        Finset.insert_subset_iff]
  calc
    _ ≤ _ := bound
    _ ≤ _ := card_union_le _ _
    _ = B.card.choose 2 + Bᶜ.card.choose 2 := by simp [card_powersetCard]
    _ ≤ _ := by simpa using choose_split B.card Bᶜ.card hB hBc

private def terminal {n : ℕ} (hn : 2 ≤ n) (a : Fin n) : KingmanBranch n :=
  ⟨⟨n, mem_Icc.mpr ⟨hn, le_rfl⟩⟩, a⟩

private theorem terminal_mem {n : ℕ} (hn : 2 ≤ n) (a : Fin n) (h : RankedHistory n)
    (s : LineagePair n) : terminal hn a ∈ pairPath h s.val ↔ a ∈ s.val := by
  have H : branchBlock h (terminal hn a) = {a} := by
    simp [branchBlock, terminal, blocksAfter, List.getD_eq_getElem?_getD]
  simp only [pairPath, mem_filter, mem_univ, true_and, H]
  by_cases ha : a ∈ s.val <;> simp [ha]

private theorem exp_window {r : ℝ} (hr : 0 < r) : 0 < (expMeasure r) (Set.Ioc 1 2) := by
  let _ := isProbabilityMeasure_expMeasure hr
  have H : 0 < (expMeasure r).real (Set.Ioc 1 2) := by
    rw [show Set.Ioc (1 : ℝ) 2 = Set.Iic 2 \ Set.Iic 1 by ext x; simp,
      measureReal_sdiff (Set.Iic_subset_Iic.mpr (by norm_num)) measurableSet_Iic,
      ← cdf_eq_real, ← cdf_eq_real, cdf_expMeasure_eq hr, cdf_expMeasure_eq hr]
    norm_num
    linarith [Real.exp_lt_exp.mpr (by linarith : -(r * 2) < -r)]
  exact ENNReal.toReal_pos_iff.mp H |>.1

private def box {n : ℕ} (hn : 2 ≤ n) (a : Fin n) (x : ℝ) : Set (Outcome n) :=
  ((Set.univ.pi fun _ : Icc 2 n => Set.Ioc (1 : ℝ) 2) ×ˢ Set.univ) ×ˢ
    Set.univ.pi fun j : Clock n => if j = (true, terminal hn a) then Set.Iic x else Set.Ioi (2 * x)

private theorem box_pos {n : ℕ} (hn : 2 ≤ n) (a : Fin n) {x : ℝ} (hx : 0 < x) :
    0 < law n (box hn a x) := by
  simp only [box, law, kingmanGenealogyMeasure, piMeasure, Measure.prod_prod,
    Measure.pi_pi, measure_univ, mul_one]
  simp only [pos_iff_ne_zero, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  refine ⟨fun k _ => (exp_window (KingmanTimes.choose_two_pos k.2)).ne', fun j _ => ?_⟩
  · apply ne_of_gt
    split
    · have h : 0 < (expMeasure 1).real (Set.Iic x) := by
        rw [← cdf_eq_real, cdf_expMeasure_eq one_pos, ite_eq_left hx.le]
        simpa using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
      exact (ENNReal.toReal_pos_iff.mp h).1
    · have h : 0 < (expMeasure 1).real (Set.Ioi (2 * x)) := by
        rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
          ← cdf_eq_real, cdf_expMeasure_eq one_pos, ite_eq_left (by positivity)]
        linarith [Real.exp_pos (-(1 * (2 * x)))]
      exact (ENNReal.toReal_pos_iff.mp h).1

private theorem box_hit {n : ℕ} {N w : ℝ} (hN : 0 < N) (hw : 0 < w) (hn : 2 ≤ n)
    (a : Fin n) {ω : Outcome n} (hω : ω ∈ box hn a (N * w)) (s : LineagePair n) :
    hit .right N w s ω = if a ∈ s.val then 0 else 1 := by
  have times (k : Icc 2 n) : 1 < ω.1.1 k ∧ ω.1.1 k ≤ 2 := hω.1.1 k (Set.mem_univ _)
  have len (b : KingmanBranch n) : exposure N ω.1 b = N * ω.1.1 b.1 := by
    simp [exposure, kingmanBranchLength, Real.coe_toNNReal _ ((times _).1.le.trans' zero_le_one)]
  have clocks (j : Clock n) := hω.2 j (Set.mem_univ _)
  split
  · rename_i ha
    have hfail : hit .right N w s ω ≠ 1 := by
      intro h
      have hb := (right_iff hw s ω).mp h (terminal hn a) ((terminal_mem hn a _ s).mpr ha)
      rw [len] at hb
      have hshort : ω.2 (true, terminal hn a) ≤ N * w := by simpa using clocks (true, terminal hn a)
      have htime := times (terminal hn a).1
      nlinarith [hb (mul_pos hN (zero_lt_one.trans htime.1)),
        mul_pos (mul_pos hw hN) (sub_pos.mpr htime.1)]
    unfold hit at hfail ⊢; split <;> simp_all
  · rename_i ha
    apply (right_iff hw s ω).mpr
    intro b hb _
    have hne : b ≠ terminal hn a := fun h => ha ((terminal_mem hn a _ s).mp (h ▸ hb))
    have hlong : 2 * (N * w) < ω.2 (true, b) := by simpa [hne] using clocks (true, b)
    rw [len]; nlinarith [mul_nonneg (mul_pos hw hN).le (sub_nonneg.mpr (times b.1).2)]

private theorem count_avoiding {n : ℕ} (a : Fin n) :
    (∑ j : LineagePair n, if a ∈ j.val then (0 : ℝ) else 1) = ((n - 1).choose 2 : ℝ) := by
  classical
  simp_rw [← ite_not (a ∈ _) (1 : ℝ) 0]
  rw [sum_boole]; apply congrArg Nat.cast
  calc
    _ = ((univ.erase a).powersetCard 2).card := by
      refine card_bij (fun s _ => s.val) (fun s h => ?_) (fun _ _ _ _ h => Subtype.ext h) ?_
      · refine mem_powersetCard.mpr ⟨fun j hj => mem_erase.mpr ⟨?_, mem_univ _⟩, s.2⟩
        exact fun he => (mem_filter.mp h).2 (he ▸ hj)
      · intro B hB
        obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hB
        exact ⟨⟨B, hc⟩, mem_filter.mpr ⟨mem_univ _, fun ha => (mem_erase.mp (hsub ha)).1 rfl⟩, rfl⟩
    _ = _ := by simp [card_powersetCard, card_erase_of_mem]

private theorem sign_obstruction {n m : ℕ} (f : Fin n ↪ Fin m) {N w : ℝ}
    (hn : 3 ≤ n) (hN : 0 < N) (hw : 0 < w)
    (hgap : 0 < ((n - 1).choose 2 : ℝ) - ((n.choose 2 : ℝ) - 1) * (1 + 2 * N * w)⁻¹) :
    ¬ ConditionalSign (law m) (fun j => hit .right N w (liftPair f j)) := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  let i : LineagePair n := ⟨{a, b}, by simp [hab]⟩
  have hai : a ∈ i.val := mem_insert_self _ _
  have hnm : n ≤ m := by simpa using Fintype.card_le_of_embedding f
  have hm : 2 ≤ m := by omega
  have hc : (n.choose 2 : ℝ) = ((n - 1).choose 2 : ℝ) + ((n : ℝ) - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp [Nat.choose_succ_succ]; ring
  apply sign_excludes_atom (law m) (fun j => hit .right N w (liftPair f j)) i (1 + 2 * N * w)⁻¹
    (((n - 1).choose 2 : ℝ) - ((n.choose 2 : ℝ) - 1) * (1 + 2 * N * w)⁻¹)
    (fun _ => measurable_hit ..)
    (fun j u => by unfold hit; split <;> simp) (fun j => integral_hit_right (liftPair f j) hN hw)
    (by positivity) hgap
  · apply ENNReal.toReal_pos (ne_of_gt ((box_pos hm (f a) (mul_pos hN hw)).trans_le
      (measure_mono (fun ω hω => ?_)))) (measure_ne_top _ _)
    change _ - _ - _ = _
    simp_rw [box_hit hN hw hm (f a) hω]
    simpa [liftPair, hai, card_lineagePair] using
      congrArg (fun z : ℝ => z - ((n.choose 2 : ℝ) - 1) * (1 + 2 * N * w)⁻¹) (count_avoiding a)
  · intro ω hω
    rw [card_lineagePair] at hω
    by_cases hall : ∀ j, hit .right N w (liftPair f j) ω = 1
    · simp only [hall, sum_const, card_univ, card_lineagePair, nsmul_eq_mul, mul_one] at hω
      have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hbnd := right_count_le_of_miss f hw ω j hj
      by_cases hi : hit .right N w (liftPair f i) ω = 1
      · rw [hi] at hω; linarith
      · unfold hit at hi ⊢; split <;> simp_all

/-- Above `Nw = 1/(n - 1)`, the right-sided conditional sign fails on any fixed `n` labels of
one (possibly larger) sampled tree. The positive-probability event is that a terminal branch
of a chosen endpoint alone is short. This asserts nothing about spanning segments. -/
theorem not_conditionalSign_right {n m : ℕ} (f : Fin n ↪ Fin m) {N w : ℝ} (hn : 3 ≤ n)
    (hN : 0 < N) (hw : 0 < w) (hx : 1 / ((n : ℝ) - 1) < N * w) :
    ¬ ConditionalSign (law m) (fun s => hit .right N w (liftPair f s)) := by
  apply sign_obstruction f hn hN hw
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have H := (div_lt_iff₀ (by linarith : 0 < (n : ℝ) - 1)).mp hx
  rw [← div_eq_mul_inv, sub_pos, div_lt_iff₀ (by positivity), Nat.cast_choose_two,
    Nat.cast_choose_two, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  nlinarith [mul_pos (show 0 < (n : ℝ) - 2 by linarith) (sub_pos.mpr H)]

/-- The right-sided sign cannot hold eventually along the regime of the scalar CLT,
or in any embedded block of the row. The obstruction concerns this sufficient condition,
not convergence in law. -/
theorem Regime.eventually_not_conditionalSign_right {n m : ℕ → ℕ} {N w : ℕ → ℝ}
    (h : Regime n N w) (f : (k : ℕ) → Fin (n k) ↪ Fin (m k)) :
    ∀ᶠ k in atTop, ¬ ConditionalSign (law (m k))
      (fun s => hit .right (N k) (w k) (liftPair (f k) s)) := by
  filter_upwards [h.sample_increases.eventually (eventually_ge_atTop 3),
    h.scaled_increases.eventually (eventually_gt_atTop 1)] with k hn hx
  apply not_conditionalSign_right (f k) hn (h.population_pos _) (h.threshold_pos _)
  have hnR : (3 : ℝ) ≤ n k := by exact_mod_cast hn
  exact lt_trans ((div_lt_iff₀ (by linarith : 0 < (n k : ℝ) - 1)).mpr (by linarith) :
    1 / ((n k : ℝ) - 1) < 1) hx

/-- On a single tree the right-sided eventual sign assumption is incompatible with the
scaling regime. This leaves the distributional limit without that assumption open. -/
theorem Regime.not_eventually_sign_right {n : ℕ → ℕ} {N w : ℕ → ℝ} (h : Regime n N w) :
    ¬ (∀ᶠ k in atTop, ConditionalSign (law (n k)) (hit .right (N k) (w k))) := by
  intro hall
  have hh := h.eventually_not_conditionalSign_right fun k => Function.Embedding.refl (Fin (n k))
  obtain ⟨k, hk, hnot⟩ := (hall.and hh).exists
  exact hnot (by simpa [liftPair] using hk)

/-- In a nonempty collection of equal-sized blocks on one tree, even a fixed block cannot
satisfy the eventual right-sided sign assumption. No finite-block independence is used. -/
theorem Regime.not_eventually_block_sign_right {n : ℕ → ℕ} {N w : ℕ → ℝ} (h : Regime n N w)
    {ℓ : ℕ} (i : Fin ℓ) : ¬ (∀ᶠ k in atTop, ConditionalSign (law (ℓ * n k))
      (fun s : LineagePair (n k) => hit .right (N k) (w k) (blockPair i s))) := by
  intro hall
  let e (k) : Fin (n k) ↪ Fin (ℓ * n k) :=
    (⟨fun a => (i, a), fun _ _ he => congrArg Prod.snd he⟩ : Fin (n k) ↪ Fin ℓ × Fin (n k)).trans
      finProdFinEquiv.toEmbedding
  obtain ⟨k, hk, hnot⟩ := (hall.and (h.eventually_not_conditionalSign_right e)).exists
  exact hnot hk

/-- At four leaves and scaled population one, the one-sided conditional sign premise fails
on the actual probability space. No marginal probability or CLT is assumed. -/
theorem not_conditionalSign_four : ¬ ConditionalSign (law 4) (hit .right 1 1) := by
  have h := sign_obstruction (Function.Embedding.refl (Fin 4)) (N := 1) (w := 1)
    (by decide) one_pos one_pos (by norm_num [Nat.choose])
  simpa [liftPair] using h

end Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD
