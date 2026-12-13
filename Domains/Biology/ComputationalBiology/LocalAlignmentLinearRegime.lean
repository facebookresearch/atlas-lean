/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.AlignmentScorePhaseTransitionTendstoGlobalScoreDiv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The linear regime of local alignment scores

For positive limiting global score per letter, maximizing over all pairs of nonempty
contiguous windows does not change the limit in probability.

Source: Arratia and Waterman (1994), Lemma 3 (not read; unverified). Proof derived here.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.AlignmentScorePhaseTransitionWanted

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.ComputationalBiology.SequenceComparisonShared (IIDLetters)

section Score

variable {α : Type*}

/-- **Local score.** `M_n`, the best optimal score over pairs of nonempty contiguous regions
`X_{i+1} … X_{i+l}` and `Y_{j+1} … Y_{j+l'}` of the first `n` letters: `1 ≤ l`, `i + l ≤ n`,
`1 ≤ l'` and `j + l' ≤ n`, as in equations (1)–(2) (pp. 203–204, `1 ≤ g + 1 ≤ g + i ≤ n` and
`1 ≤ h + 1 ≤ h + j ≤ n`). The paper defines `M_n` for `n ≥ 1`; for `n = 0` there is no such pair
and `M_0` is `sSup ∅ = 0`, Lean's value for an empty supremum. The theorems below are limits as
`n → ∞`, which that value does not affect. `Cslib.Algorithms.Lean.localScore` is the
integer-valued counterpart over pairs of infixes, but it admits empty infixes, so it is never
below `0`, the score of two empty words. -/
noncomputable def localScore (μ δ : ℝ) (X Y : ℕ → α) (n : ℕ) : ℝ :=
  sSup ((fun c : ℕ × ℕ × ℕ × ℕ => optScore μ δ (window X c.1 c.2.1) (window Y c.2.2.1 c.2.2.2)) ''
    {c | 0 < c.2.1 ∧ c.1 + c.2.1 ≤ n ∧ 0 < c.2.2.2 ∧ c.2.2.1 + c.2.2.2 ≤ n})

end Score

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- The local score `M_n(ω)` of the letters at the outcome `ω`. -/
noncomputable def M (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℝ :=
  localScore μ δ (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) n


namespace LocalRegime

private abbrev Indices := ℕ × ℕ × ℕ × ℕ

private def admissible (n : ℕ) : Set Indices :=
  {c | 0 < c.2.1 ∧ c.1 + c.2.1 ≤ n ∧ 0 < c.2.2.2 ∧ c.2.2.1 + c.2.2.2 ≤ n}

private lemma finite_indices (n : ℕ) : (admissible n).Finite := by
  apply (Set.finite_Iic ((n, n, n, n) : Indices)).subset
  rintro ⟨i, u, j, v⟩ ⟨_, h₁, _, h₂⟩
  change i ≤ n ∧ u ≤ n ∧ j ≤ n ∧ v ≤ n
  dsimp at h₁ h₂
  omega

private noncomputable abbrev score (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α) (c : Indices) (ω : Ω) :=
  optScore μ δ (window (fun k => Z (.inl k) ω) c.1 c.2.1)
    (window (fun k => Z (.inr k) ω) c.2.2.1 c.2.2.2)

omit [MeasurableSpace Ω] [MeasurableSpace α] in
private lemma full_le (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    globalScore μ δ Z n ω ≤ M μ δ Z n ω := by
  let f (c) := score μ δ Z c ω
  have full : (0, n, 0, n) ∈ admissible n := ⟨hn, by simp, hn, by simp⟩
  change f (0, n, 0, n) ≤ sSup (f '' admissible n)
  exact le_csSup ((finite_indices n).image f).bddAbove (Set.mem_image_of_mem f full)

private abbrev Grid (n : ℕ) := Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)
private def idx {n : ℕ} (p : Grid n) : Indices := (p.1, p.2.1, p.2.2.1, p.2.2.2)

private lemma local_tail [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z)
    (μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (ha : 0 ≤ growthConst P μ δ Z)
    (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    P.real {ω | (growthConst P μ δ Z + ε) * n ≤ M μ δ Z n ω} ≤
      ((n : ℝ) + 1) ^ 4 * Real.exp (-(ε ^ 2 / (1 + μ) ^ 2) * n) := by
  classical
  let s := (growthConst P μ δ Z + ε) * n
  let E (p : Grid n) : Set Ω := {ω | idx p ∈ admissible n ∧ s ≤ score μ δ Z (idx p) ω}
  have inc : {ω | s ≤ M μ δ Z n ω} ⊆ ⋃ p, E p := by
    intro ω h
    let f (c) := score μ δ Z c ω
    have ne : (admissible n).Nonempty := ⟨(0, n, 0, n), hn, by simp, hn, by simp⟩
    obtain ⟨⟨i, u, j, v⟩, fit, top⟩ := (ne.image f).csSup_mem ((finite_indices n).image f)
    obtain ⟨hu, eu, hv, ev⟩ := fit
    dsimp at hu eu hv ev
    let p : Grid n := (⟨i, by omega⟩, ⟨u, by omega⟩, ⟨j, by omega⟩, ⟨v, by omega⟩)
    exact Set.mem_iUnion.mpr ⟨p, ⟨hu, eu, hv, ev⟩,
      (show s ≤ sSup (f '' admissible n) from h).trans_eq top.symm⟩
  have single (p : Grid n) : P.real (E p) ≤ Real.exp (-(ε ^ 2 / (1 + μ) ^ 2) * n) := by
    by_cases hp : idx p ∈ admissible n
    · have b := prob_windowScore_ge_growth_add_le P Z hZ μ δ hμ hδ ha p.1 p.2.2.1 p.2.1 p.2.2.2 n
        hp.1 hp.2.2.1 (Nat.le_of_lt_succ p.2.1.isLt) (Nat.le_of_lt_succ p.2.2.2.isLt) ε hε
      have sub : E p ⊆ {ω | s ≤ score μ δ Z (idx p) ω} := fun {_} h => h.2
      exact (measureReal_mono (μ := P) sub).trans b
    · simp only [E, hp, false_and, Set.ofPred_false, measureReal_empty]
      exact (Real.exp_pos _).le
  apply ((measureReal_mono inc).trans (measureReal_iUnion_fintype_le E)).trans
  calc
    _ ≤ ∑ _p : Grid n, Real.exp (-(ε ^ 2 / (1 + μ) ^ 2) * n) :=
      Finset.sum_le_sum fun p _ => single p
    _ = _ := by simp [Grid]; ring

-- Each global score depends measurably on finitely many coordinates, none at index zero.
private lemma measurable_global [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ) (n : ℕ) :
    Measurable (globalScore μ δ Z n) := by
  let F (x : Fin n ⊕ Fin n → α) := optScore μ δ (List.ofFn (fun k => x (.inl k)))
    (List.ofFn (fun k => x (.inr k)))
  let read (ω : Ω) (k : Fin n ⊕ Fin n) :=
    Z (Sum.map Nat.succ Nat.succ (Sum.map Fin.val Fin.val k)) ω
  have hm : Measurable read := measurable_pi_iff.mpr fun k => hZ.measurable _
  suffices eq : globalScore μ δ Z n = F ∘ read by rw [eq]; exact (measurable_of_countable _).comp hm
  funext ω; unfold globalScore; dsimp only [Function.comp_apply, F]
  congr 1 <;> apply List.ext_getElem (by simp [window]) <;> intro k hk hk' <;>
    simp [window, read, Nat.add_comm]

end LocalRegime

/-- **Linear regime** (Arratia and Waterman 1994, Lemma 3): for i.i.d. letters from a countable
alphabet with measurable singletons, under a probability measure, and finite penalties
`0 ≤ μ`, `0 ≤ δ`, if `a(μ, δ) > 0` then `M_n / n → a(μ, δ)` and `S_n / n → a(μ, δ)` in
probability.

Source: Arratia and Waterman (1994), Lemma 3 and equation (14) (p.209) (not read; unverified).
Proof derived here. -/
public theorem tendstoInMeasure_localScore_div [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z)
    (μ δ : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (ha : 0 < growthConst P μ δ Z) :
    TendstoInMeasure P (fun n ω => M μ δ Z n ω / n) atTop
        (fun _ => growthConst P μ δ Z) ∧
      TendstoInMeasure P (fun n ω => globalScore μ δ Z n ω / n) atTop
        (fun _ => growthConst P μ δ Z) := by
  let a := growthConst P μ δ Z
  have global := tendstoInMeasure_of_tendsto_ae
    (fun n => ((LocalRegime.measurable_global P Z hZ μ δ n).div_const (n : ℝ)).aestronglyMeasurable)
    (tendsto_globalScore_div P Z hZ μ δ hμ hδ).2
  refine ⟨?_, global⟩
  rw [tendstoInMeasure_iff_dist] at global ⊢
  intro ε hε
  let c := ε ^ 2 / (1 + μ) ^ 2
  have hc : 0 < c := div_pos (sq_pos_of_pos hε) (sq_pos_of_pos (by linarith))
  let bound (n : ℕ) := (16 : ℝ) * ((n : ℝ) ^ 4 * Real.exp (-c * n))
  have vanishes : Tendsto bound atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 : ℕ) c hc).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [bound, Function.comp_def, Real.rpow_natCast, mul_zero] using
      (tendsto_const_nhds (x := (16 : ℝ))).mul h
  let U (n : ℕ) := {ω | (a + ε) * n ≤ M μ δ Z n ω}
  have up : Tendsto (fun n => P (U n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n => ENNReal.ofReal (bound n)) atTop (𝓝 0) by
        simpa using ENNReal.tendsto_ofReal vanishes) (Eventually.of_forall fun _ => bot_le)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (U n))]
    apply ENNReal.ofReal_le_ofReal
    apply (LocalRegime.local_tail P Z hZ μ δ hμ hδ ha.le n hn ε hε).trans
    have le : ((n : ℝ) + 1)^4 ≤ (2 * (n : ℝ)) ^ 4 := by
      gcongr; exact_mod_cast (show n + 1 ≤ 2 * n by omega)
    calc
      _ ≤ (2 * (n : ℝ)) ^ 4 * Real.exp (-c * n) := mul_le_mul_of_nonneg_right le (Real.exp_pos _).le
      _ = _ := by dsimp only [bound]; ring
  let D (n : ℕ) := {ω | ε ≤ dist (globalScore μ δ Z n ω / n) a}
  have both : Tendsto (fun n => P (D n) + P (U n)) atTop (𝓝 0) := by
    simpa only [add_zero] using (global ε hε).add up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds both
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply (measure_mono _).trans (measure_union_le (D n) (U n))
  intro ω h
  change ε ≤ dist (M μ δ Z n ω / n) a at h
  rw [Real.dist_eq, le_abs] at h
  rcases h with upper | lower
  · right
    change (a + ε) * (n : ℝ) ≤ M μ δ Z n ω
    apply (le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).mp
    linarith
  · left; change ε ≤ dist (globalScore μ δ Z n ω / n) a
    rw [Real.dist_eq, le_abs]; right
    have cmp := div_le_div_of_nonneg_right (LocalRegime.full_le μ δ Z hn ω) (Nat.cast_nonneg n)
    linarith

end WantedExt.Biology.ComputationalBiology.AlignmentScorePhaseTransitionWanted
