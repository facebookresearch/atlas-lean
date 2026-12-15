/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionStepFlags
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Product-J1 retiming after matching the partition endpoints -/

@[expose] public section

open Set Filter Topology
open scoped NNReal Topology

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

open ReactionGrid ReactionPathTimeChange

-- The grid's maximum sampling lag on its finite horizon.
noncomputable def gridDelay (k : ℕ) : ℝ≥0 := 1 / ((k : ℝ≥0) + 1)

lemma gridDelay_pos (k : ℕ) : 0 < gridDelay k := by unfold gridDelay; positivity

lemma tendsto_gridDelay : Tendsto (fun k ↦ (gridDelay k : ℝ)) atTop (𝓝 0) := by
  simpa only [gridDelay, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma continuousAt_reaction_zero {d : ℕ} (X : ReactionPath d) :
    ContinuousAt X.toFun 0 := by
  have h := (isRightContinuous_iff_continuousWithinAt_Ici.mp X.cadlag.isRightContinuous) 0
  have he : Ici (0 : ℝ≥0) = univ := by ext t; simp
  rwa [he, continuousWithinAt_univ] at h

-- Exact retiming of a grid sampled from a matched prefix. Fix a continuity horizon of the
-- reference path. If the mesh and grid lag are small compared to its jump gaps and distance from
-- those jumps to the horizon, shift the moved jumps to the grid and align them exactly.
--
-- Source: derived here by aligning the reached step flags, including steps at cell boundaries.
theorem exists_retime_matched_grid {d : ℕ} (X : ReactionPath d) (Y : ℝ≥0 → Fin d → ℝ)
    {s : ℕ → ℝ≥0} (hs : IsPartition s) {K : ℕ} (hm : MatchedStepPrefix s K X.toFun Y)
    {T δ : ℝ≥0} (hT : T ≤ s K) (hTc : ContinuousAt X.toFun T)
    (hw : ∀ m, s (m + 1) - s m ≤ δ) (k : ℕ) (hk : T ≤ (k : ℝ≥0) + 1)
    (heOne : (δ : ℝ) + gridDelay k < 1)
    (hMargin : ∀ u ∈ Icc (0 : ℝ≥0) (T + 1), ¬ ContinuousAt X.toFun u →
      3 * ((δ : ℝ) + gridDelay k) < (u : ℝ) ∧
        3 * ((δ : ℝ) + gridDelay k) < |(u : ℝ) - (T : ℝ)|)
    (hGap : ∀ u ∈ Icc (0 : ℝ≥0) (T + 1), ∀ v ∈ Icc (0 : ℝ≥0) (T + 1),
      ¬ ContinuousAt X.toFun u → ¬ ContinuousAt X.toFun v → u ≠ v →
        6 * ((δ : ℝ) + gridDelay k) < |(u : ℝ) - (v : ℝ)|) :
    ∃ γ : Icc (0 : ℝ≥0) T ≃o Icc 0 T,
      (∀ t, |((γ t : ℝ≥0) : ℝ) - (t.val : ℝ)| ≤ (δ : ℝ) + gridDelay k) ∧
      ∀ t, Y (sample k (γ t)) = X t := by
  classical
  let e : ℝ≥0 := δ + gridDelay k
  have he : (e : ℝ) = (δ : ℝ) + (gridDelay k : ℝ) := NNReal.coe_add _ _
  have he0 : 0 < (e : ℝ) := NNReal.coe_pos.mpr ((gridDelay_pos k).trans_le
    (le_add_of_nonneg_left zero_le))
  have hm' (m : ℕ) : s m < s (m + 1) := hs.2.1 (Nat.lt_succ_self _)
  choose u hu hX using fun m : Fin K ↦
    ((hm.2 m.val m.isLt).1).exists_stepTime (hm' m.val)
  choose v hv hY using fun m : Fin K ↦
    ((hm.2 m.val m.isLt).2).exists_stepTime (hm' m.val)
  let U (m : ℕ) := if h : m < K then u ⟨m, h⟩ else 0
  let V (m : ℕ) := if h : m < K then v ⟨m, h⟩ else 0
  have hu' (m : ℕ) (hh : m < K) : U m ∈ Ioc (s m) (s (m + 1)) := by
    simpa only [U, dite_eq_left hh] using hu ⟨m, hh⟩
  have hv' (m : ℕ) (hh : m < K) : V m ∈ Ioc (s m) (s (m + 1)) := by
    simpa only [V, dite_eq_left hh] using hv ⟨m, hh⟩
  have hformX (m : ℕ) (hh : m < K) (t : ℝ≥0) (ht : t ∈ Icc (s m) (s (m + 1))) :
      X t = if t < U m then X (s m) else X (s (m + 1)) := by
    simpa only [U, dite_eq_left hh] using hX ⟨m, hh⟩ t ht
  have hformY (m : ℕ) (hh : m < K) (t : ℝ≥0) (ht : t ∈ Icc (s m) (s (m + 1))) :
      Y t = if t < V m then Y (s m) else Y (s (m + 1)) := by
    simpa only [V, dite_eq_left hh] using hY ⟨m, hh⟩ t ht
  have hActive (m : ℕ) (hh : m < K) (ha : X (s m) ≠ X (s (m + 1))) :
      ¬ ContinuousAt X.toFun (U m) := not_continuousAt_stepTime (hu' m hh) ha (hformX m hh)
  have hdiff (m : ℕ) (hh : m < K) : |(V m : ℝ) - (U m : ℝ)| ≤ (δ : ℝ) := by
    have h := NNReal.coe_le_coe.mpr (hw m)
    rw [NNReal.coe_sub (hm' m).le] at h
    have h₁ := NNReal.coe_le_coe.mpr (hu' m hh).1.le
    have h₂ := NNReal.coe_le_coe.mpr (hu' m hh).2
    have h₃ := NNReal.coe_le_coe.mpr (hv' m hh).1.le
    have h₄ := NNReal.coe_le_coe.mpr (hv' m hh).2
    exact abs_le.mpr ⟨by linarith only [h, h₂, h₃], by linarith only [h, h₁, h₄]⟩
  have hkn (m : ℕ) (hh : m < K) : |(knot k (V m) : ℝ) - (U m : ℝ)| ≤ e := by
    have hlow := NNReal.coe_le_coe.mpr (le_knot k (V m))
    have hup : (knot k (V m) : ℝ) < (V m : ℝ) + (gridDelay k : ℝ) := by
      rw [← NNReal.coe_add]
      exact NNReal.coe_lt_coe.mpr (knot_lt_add_mesh k (V m))
    have hb := abs_le.mp (hdiff m hh)
    rw [he]
    exact abs_le.mpr ⟨by linarith only [hlow, hb.1, NNReal.coe_nonneg (gridDelay k)],
      by linarith only [hup, hb.2]⟩
  let J := {m : ℕ // m < K ∧ X (s m) ≠ X (s (m + 1)) ∧ U m < T}
  let lo (j : J) := U j.val - 2 * e
  let hi (j : J) := U j.val + 2 * e
  have hJ (j : J) : U j.val ∈ Icc (0 : ℝ≥0) (T + 1) :=
    ⟨zero_le, j.2.2.2.le.trans (le_add_of_nonneg_right zero_le)⟩
  have hmar (j : J) : 3 * (e : ℝ) < (U j.val : ℝ) ∧
      3 * (e : ℝ) < (T : ℝ) - (U j.val : ℝ) := by
    have h := hMargin (U j.val) (hJ j) (hActive j.val j.2.1 j.2.2.1)
    rw [abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr j.2.2.2.le))] at h
    exact ⟨by simpa only [he] using h.1, by rw [he]; linarith only [h.2]⟩
  have hlo (j : J) : (lo j : ℝ) = (U j.val : ℝ) - 2 * (e : ℝ) := by
    change ((U j.val - 2 * e : ℝ≥0) : ℝ) = _
    have hp : 2 * e ≤ U j.val := NNReal.coe_le_coe.mp (by
      push_cast; linarith only [(hmar j).1, he0])
    rw [NNReal.coe_sub hp]
    push_cast
    rfl
  have hhi (j : J) : (hi j : ℝ) = (U j.val : ℝ) + 2 * (e : ℝ) := by
    change ((U j.val + 2 * e : ℝ≥0) : ℝ) = _
    push_cast
    rfl
  have hin (j : J) : U j.val ∈ Ioo (lo j) (hi j) := by
    constructor <;> apply NNReal.coe_lt_coe.mp
    · rw [hlo]; linarith only [he0]
    · rw [hhi]; linarith only [he0]
  have hout (j : J) : knot k (V j.val) ∈ Ioo (lo j) (hi j) := by
    have hb := abs_le.mp (hkn j.val j.2.1)
    constructor <;> apply NNReal.coe_lt_coe.mp
    · rw [hlo]; linarith only [hb.1, he0]
    · rw [hhi]; linarith only [hb.2, he0]
  have hib (j : J) : hi j ≤ T := by
    apply NNReal.coe_le_coe.mp
    rw [hhi]
    linarith only [(hmar j).2, he0]
  have hdis : Pairwise fun i j : J ↦ Disjoint (Ioo (lo i) (hi i)) (Ioo (lo j) (hi j)) := by
    intro i j hij
    have hmono {m n : ℕ} (hm : m < K) (hn : n < K) (hmn : m < n) : U m < U n := by
      exact ((hu' m hm).2.trans (hs.2.1.monotone (Nat.succ_le_of_lt hmn))).trans_lt (hu' n hn).1
    have hneq : U i.val ≠ U j.val := by
      rcases lt_or_gt_of_ne (fun h ↦ hij (Subtype.ext h)) with h | h
      · exact (hmono i.2.1 j.2.1 h).ne
      · exact (hmono j.2.1 i.2.1 h).ne'
    have hg := hGap (U i.val) (hJ i) (U j.val) (hJ j)
      (hActive i.val i.2.1 i.2.2.1) (hActive j.val j.2.1 j.2.2.1) hneq
    rw [← he] at hg
    refine disjoint_left.mpr fun t ht ht' ↦ ?_
    have h₁ := NNReal.coe_lt_coe.mpr ht.1
    have h₂ := NNReal.coe_lt_coe.mpr ht.2
    have h₃ := NNReal.coe_lt_coe.mpr ht'.1
    have h₄ := NNReal.coe_lt_coe.mpr ht'.2
    rw [hlo] at h₁ h₃
    rw [hhi] at h₂ h₄
    by_cases hz : (U i.val : ℝ) ≤ U j.val
    · rw [abs_of_nonpos (sub_nonpos.mpr hz)] at hg
      linarith only [hg, h₂, h₃, he0]
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hz))] at hg
      linarith only [hg, h₁, h₄, he0]
  obtain ⟨γ, hγ, hγk⟩ := exists_align_knots (T := T) he0.le lo hi (fun j ↦ U j.val)
    (fun j ↦ knot k (V j.val)) hin hout hib hdis (fun j ↦ hkn j.val j.2.1)
  refine ⟨γ, fun t ↦ (hγ t).trans_eq he, fun t ↦ ?_⟩
  symm
  apply eq_of_matching_step_flags s X.toFun Y U V hs.2.1.monotone hm.1 hu' hv' hformX hformY
    (show t.val ∈ Icc (s 0) (s K) from ⟨hs.1.symm ▸ zero_le, t.2.2.trans hT⟩)
    (show sample k (γ t) ∈ Icc (s 0) (s K) from
      ⟨hs.1.symm ▸ zero_le, (sample_le _ _).trans ((γ t).2.2.trans hT)⟩)
  intro m hm ha
  by_cases hit : U m < T
  · let j : J := ⟨m, hm, ha, hit⟩
    let a : Icc (0 : ℝ≥0) T := ⟨U m, zero_le, hit.le⟩
    have hh : (γ a : ℝ≥0) = knot k (V m) := hγk j
    have heq : U m ≤ t.val ↔ (γ a : ℝ≥0) ≤ γ t := by
      change a ≤ t ↔ γ a ≤ γ t
      exact γ.le_iff_le.symm
    rw [heq, hh]
    exact (le_sample_iff_knot_le k (V m) ((γ t).2.2.trans hk)).symm
  · have hneq : U m ≠ T := fun h ↦ hActive m hm ha (h.symm ▸ hTc)
    have huT : T < U m := lt_of_le_of_ne (le_of_not_gt hit) hneq.symm
    have hvT : T < V m := by
      have hdist := (abs_le.mp (hdiff m hm)).1
      have he' := NNReal.coe_nonneg (gridDelay k)
      apply NNReal.coe_lt_coe.mp
      by_cases hU : U m ≤ T + 1
      · have hmar := (hMargin (U m) ⟨zero_le, hU⟩ (hActive m hm ha)).2
        rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huT.le))] at hmar
        linarith only [hmar, hdist, he', NNReal.coe_nonneg δ]
      · have hh := NNReal.coe_lt_coe.mpr (lt_of_not_ge hU)
        rw [NNReal.coe_add, NNReal.coe_one] at hh
        linarith only [hh, hdist, heOne, he']
    exact iff_of_false (huT.not_ge ∘ fun h ↦ h.trans t.2.2)
      (hvT.not_ge ∘ fun h ↦ h.trans ((sample_le _ _).trans (γ t).2.2))

-- Matched prefixes with vanishing mesh and grid lag converge in J1. The approximating evaluations
-- need not themselves already define a path on the whole half-line. It suffices that, eventually
-- on each compact horizon, their cells match those of the lattice reference. The finite grids
-- turn those evaluations into whole càdlàg paths.
--
-- Source: derived here by exact alignment on each continuity horizon.
theorem j1Converges_matched_prefix_grids {d : ℕ} (X : ReactionPath d)
    (hX : ∀ t, X t ∈ range (integerVector d))
    (Y : ℕ → ℝ≥0 → Fin d → ℝ) (s : ℕ → ℕ → ℝ≥0) (hs : ∀ n, IsPartition (s n))
    (δ : ℕ → ℝ≥0) (hδ : Tendsto (fun n ↦ (δ n : ℝ)) atTop (𝓝 0))
    (hw : ∀ n m, s n (m + 1) - s n m ≤ δ n) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hm : ∀ T : ℝ≥0, ∀ᶠ n in atTop, ∃ K, T ≤ s n K ∧ MatchedStepPrefix (s n) K X.toFun (Y n)) :
    J1Converges d (fun n ↦ fromSamples (k n) (fun j ↦ Y n (grid (k n) j.val))) X := by
  let e (n : ℕ) := (δ n : ℝ) + (gridDelay (k n) : ℝ)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, Function.comp_apply, zero_add] using hδ.add (tendsto_gridDelay.comp hk)
  have hsmall (c : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ n in atTop, c * e n < b := by
    have hh : Tendsto (fun n ↦ c * e n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := c)).mul he
    exact hh.eventually (eventually_lt_nhds hb)
  apply j1Converges_of_exact_retiming he
  intro T _ hTc
  let D := {t ∈ Icc (0 : ℝ≥0) (T + 1) | ¬ ContinuousAt X.toFun t}
  let _ : Finite D := (finite_discontinuities_on_Icc X hX (T + 1)).to_subtype
  have hmar : ∀ᶠ n in atTop, ∀ t : D,
      3 * e n < (t.val : ℝ) ∧ 3 * e n < |(t.val : ℝ) - (T : ℝ)| := by
    refine (finite_univ.eventually_all.mpr ?_).mono (fun _ h t ↦ h t (mem_univ _))
    intro t _
    have ht0 : t.val ≠ 0 := fun h ↦ t.2.2 (h.symm ▸ continuousAt_reaction_zero X)
    have htT : t.val ≠ T := fun h ↦ t.2.2 (h.symm ▸ hTc)
    exact (hsmall 3 (NNReal.coe_pos.mpr (zero_lt_iff.mpr ht0))).and
      (hsmall 3 (abs_pos.mpr (sub_ne_zero.mpr fun he ↦ htT (NNReal.coe_injective he))))
  have hgap : ∀ᶠ n in atTop, ∀ t u : D, t ≠ u →
      6 * e n < |(t.val : ℝ) - (u.val : ℝ)| := by
    have hh : ∀ᶠ n in atTop, ∀ p : D × D, p.1 ≠ p.2 →
        6 * e n < |(p.1.val : ℝ) - (p.2.val : ℝ)| := by
      refine (finite_univ.eventually_all.mpr ?_).mono (fun _ h p ↦ h p (mem_univ _))
      intro p _
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun _ h ↦ (h hp).elim
      · have hn : (p.1.val : ℝ) ≠ p.2.val :=
          fun he ↦ hp (Subtype.ext (NNReal.coe_injective he))
        exact (hsmall 6 (abs_pos.mpr (sub_ne_zero.mpr hn))).mono (fun _ h _ ↦ h)
    exact hh.mono fun _ h t u hu ↦ h (t, u) hu
  have hGrid : ∀ᶠ n in atTop, T ≤ (k n : ℝ≥0) + 1 :=
    ((tendsto_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ≥0)).comp hk)) T).mono
      (fun _ h ↦ h.trans (le_add_of_nonneg_right zero_le))
  filter_upwards [hm T, hmar, hgap, hGrid, he.eventually (eventually_lt_nhds zero_lt_one)]
    with n hmatch hM hG hK hE
  obtain ⟨K, hT, hmatch⟩ := hmatch
  obtain ⟨γ, hγ, hEq⟩ := exists_retime_matched_grid X (Y n) (hs n) hmatch hT hTc
    (hw n) (k n) hK hE (fun t ht hnc ↦ hM ⟨t, ht, hnc⟩)
    (fun t ht u hu htc huc hne ↦
      hG ⟨t, ht, htc⟩ ⟨u, hu, huc⟩ (fun eq ↦ hne (congrArg Subtype.val eq)))
  exact ⟨γ, hγ, hEq⟩

end ProbabilityTheory.ReactionTimeChange
