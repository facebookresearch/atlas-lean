/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.CutAndChoose
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.NormNum

/-!
# Week 10 capstone: a worked cut-and-choose exercise

Graded exercises for divide and choose on the cake `[0, 1]` (Procaccia, *Cake Cutting
Algorithms*, Handbook of Computational Social Choice, Cambridge University Press, 2016,
§13.2 for proportionality and envy-freeness, §13.3 for cut and choose). Every exercise runs
the library protocol `MathlibExt.GameTheory.FairDivision.RobertsonWebb.cutAndChoose` on an
explicit input and checks the outcome with exact rational values.

## The input

Each valuation is a normalized nonatomic measure given by a two-step density
(`twoPiece c a b d a' b'`, density `c` on `[a, b]` plus density `d` on `[a', b']`):

* `cutter`: density `2` on `[0, 1/4]` and on `[3/4, 1]`, zero in between. Its value of
  `[0, z]` is flat at `1/2` on the plateau `z ∈ [1/4, 3/4]`.
* `strictChooser`: density `3/2` on `[0, 1/2]` and `1/2` on `(1/2, 1]`.
* `tieChooser`: density `4` on `[0, 1/8]` and `1` on `[1/2, 1]`.

## Exercises and checked answers

* 10.1 Plateau: the valid answers to `cut(0, 1/2)` for `cutter` are exactly `[1/4, 3/4]`
  (`cutter_validCuts`), and the protocol's least answer is `1/4` (`cutter_halfCut`).
  `3/4` is valid but is not the answer the protocol uses (`threeQuarters_valid_not_halfCut`).
* 10.2 Strict chooser: `cutAndChoose ![cutter, strictChooser] = ![[0, 1/4], (1/4, 1]]`
  (`cutAndChoose_strict`). Cross values `1/2, 1/2, 3/8, 5/8` (`strict_crossValues`); the
  four envy inequalities `1/2 ≤ 1/2`, `1/2 ≤ 1/2`, `3/8 < 5/8`, `5/8 ≤ 5/8`
  (`strict_envy_inequalities`), envy-freeness and proportionality from those numbers alone
  (`strict_isEnvyFree`, `strict_isProportional`).
* 10.3 Tie chooser: `cutAndChoose ![cutter, tieChooser] = ![(1/4, 1], [0, 1/4]]`
  (`cutAndChoose_tie`): the chooser is indifferent and the library's fixed tie rule takes
  `[0, y]`. All four cross values are `1/2` (`tie_crossValues`, `tie_envy_inequalities`).
* 10.4 Strict versus tie: swapping the two pieces breaks envy-freeness for the strict
  chooser (`strict_swap_not_isEnvyFree`, the chooser then has `3/8` and sees `5/8`) but not
  for the tie chooser (`tie_swap_isEnvyFree`).
* 10.5 Which cut on the plateau matters: had the cutter answered `3/4`, the strict chooser
  values `[0, 3/4]` at `7/8` and takes it (`strict_cutAt_threeQuarters`), an allocation
  different from the protocol's (`strict_cutAt_threeQuarters_ne`) that is still envy-free
  (`strict_cutAt_threeQuarters_isEnvyFree`).
* 10.6 Atoms: the point mass at `1/2` is a probability measure supported on `[0, 1]`, but
  no interval `(0, z]` has value `1/2` (`atom_no_halfCut`), and it is not the measure of
  any Robertson–Webb valuation (`atom_not_rwValuation`). The null-singleton hypothesis of
  the cut query cannot be dropped.

## Visibility

`MathlibExtTest` is a public test library: the declarations below are public so that a
teaching client can import this module and cite the exercises by name. Production modules
under `MathlibExt` must not import it.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal
open MathlibExt.GameTheory.FairDivision.RobertsonWebb

namespace MathlibExtTest.GameTheory.FairDivision.CakeDivisionExercises

/-! ### Two-step densities -/

/-- The measure with density `c` on `[a, b]` plus density `d` on `[a', b']` (overlaps add). -/
noncomputable def twoPiece (c : ℝ≥0) (a b : ℝ) (d : ℝ≥0) (a' b' : ℝ) : Measure ℝ :=
  c • volume.restrict (Icc a b) + d • volume.restrict (Icc a' b')

/-- Lebesgue measure on `[a, b]` of a closed interval. -/
theorem restrictIcc_real_Icc (a b x y : ℝ) :
    (volume.restrict (Icc a b)).real (Icc x y) = max (min y b - max x a) 0 := by
  rw [measureReal_restrict_apply measurableSet_Icc, Icc_inter_Icc, Real.volume_real_Icc]

/-- Lebesgue measure on `[a, b]` of a half-open interval; endpoints are null. -/
theorem restrictIcc_real_Ioc (a b x y : ℝ) :
    (volume.restrict (Icc a b)).real (Ioc x y) = max (min y b - max x a) 0 := by
  rw [← restrictIcc_real_Icc]
  simp only [measureReal_def]
  rw [measure_congr (Ioc_ae_eq_Icc (μ := volume.restrict (Icc a b)))]

theorem twoPiece_real (c : ℝ≥0) (a b : ℝ) (d : ℝ≥0) (a' b' : ℝ) (s : Set ℝ) :
    (twoPiece c a b d a' b').real s =
      c * (volume.restrict (Icc a b)).real s + d * (volume.restrict (Icc a' b')).real s := by
  rw [twoPiece, measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply]

theorem twoPiece_real_Icc (c : ℝ≥0) (a b : ℝ) (d : ℝ≥0) (a' b' x y : ℝ) :
    (twoPiece c a b d a' b').real (Icc x y) =
      c * max (min y b - max x a) 0 + d * max (min y b' - max x a') 0 := by
  rw [twoPiece_real, restrictIcc_real_Icc, restrictIcc_real_Icc]

theorem twoPiece_real_Ioc (c : ℝ≥0) (a b : ℝ) (d : ℝ≥0) (a' b' x y : ℝ) :
    (twoPiece c a b d a' b').real (Ioc x y) =
      c * max (min y b - max x a) 0 + d * max (min y b' - max x a') 0 := by
  rw [twoPiece_real, restrictIcc_real_Ioc, restrictIcc_real_Ioc]

/-- A two-step density of total mass one is a probability measure. -/
theorem twoPiece_isProbabilityMeasure (c : ℝ≥0) (a b : ℝ) (d : ℝ≥0) (a' b' : ℝ)
    (h : c * max (b - a) 0 + d * max (b' - a') 0 = 1) :
    IsProbabilityMeasure (twoPiece c a b d a' b') := by
  have h1 : (twoPiece c a b d a' b').real univ = 1 := by
    rw [twoPiece_real, measureReal_restrict_apply MeasurableSet.univ,
      measureReal_restrict_apply MeasurableSet.univ, univ_inter, univ_inter,
      Real.volume_real_Icc, Real.volume_real_Icc]
    exact h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h1⟩

/-- A two-step density on subintervals of `[0, 1]` puts no mass outside the cake. -/
theorem twoPiece_supported (c : ℝ≥0) (a b : ℝ) (d : ℝ≥0) (a' b' : ℝ)
    (h : Icc a b ⊆ Icc 0 1) (h' : Icc a' b' ⊆ Icc 0 1) :
    twoPiece c a b d a' b' (Icc (0 : ℝ) 1)ᶜ = 0 := by
  simp only [twoPiece, add_apply, smul_apply,
    Measure.restrict_apply measurableSet_Icc.compl,
    (disjoint_compl_left.mono_right h).inter_eq, (disjoint_compl_left.mono_right h').inter_eq,
    measure_empty, smul_zero, add_zero]

/-- A two-step density gives every point measure zero. -/
theorem twoPiece_nullSingleton (c : ℝ≥0) (a b : ℝ) (d : ℝ≥0) (a' b' : ℝ) :
    NullSingletonClass (twoPiece c a b d a' b') :=
  ⟨fun x => by simp [twoPiece]⟩

/-! ### The input valuations -/

/-- The cutter: density `2` on `[0, 1/4]` and on `[3/4, 1]`, zero on `(1/4, 3/4)`. -/
noncomputable def cutter : RWValuation where
  measure := twoPiece 2 0 (1 / 4) 2 (3 / 4) 1
  probability := twoPiece_isProbabilityMeasure _ _ _ _ _ _ (by norm_num [max_def])
  supported := twoPiece_supported _ _ _ _ _ _
    (Icc_subset_Icc le_rfl (by norm_num)) (Icc_subset_Icc (by norm_num) le_rfl)
  nullSingleton := twoPiece_nullSingleton _ _ _ _ _ _

/-- The strict chooser: density `3/2` on `[0, 1/2]` and `1/2` on `(1/2, 1]`, written as
density `1/2` on `[0, 1]` plus density `1` on `[0, 1/2]`. -/
noncomputable def strictChooser : RWValuation where
  measure := twoPiece (1 / 2) 0 1 1 0 (1 / 2)
  probability := twoPiece_isProbabilityMeasure _ _ _ _ _ _ (by norm_num [max_def])
  supported := twoPiece_supported _ _ _ _ _ _
    subset_rfl (Icc_subset_Icc le_rfl (by norm_num))
  nullSingleton := twoPiece_nullSingleton _ _ _ _ _ _

/-- The tie chooser: density `4` on `[0, 1/8]` and `1` on `[1/2, 1]`. -/
noncomputable def tieChooser : RWValuation where
  measure := twoPiece 4 0 (1 / 8) 1 (1 / 2) 1
  probability := twoPiece_isProbabilityMeasure _ _ _ _ _ _ (by norm_num [max_def])
  supported := twoPiece_supported _ _ _ _ _ _
    (Icc_subset_Icc le_rfl (by norm_num)) (Icc_subset_Icc (by norm_num) le_rfl)
  nullSingleton := twoPiece_nullSingleton _ _ _ _ _ _

/-! ### Exercise 10.1: the cutter's plateau -/

/-- The cutter's value of `[0, z]` on the cake: `2 min(z, 1/4) + 2 max(z - 3/4, 0)`. -/
theorem cutter_eval_zero {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    cutter.eval 0 z = 2 * min z (1 / 4) + 2 * max (z - 3 / 4) 0 := by
  change (twoPiece 2 0 (1 / 4) 2 (3 / 4) 1).real (Ioc 0 z) = _
  rw [twoPiece_real_Ioc, max_self, sub_zero, max_eq_left (le_min hz.1 (by norm_num)),
    min_eq_left hz.2, max_eq_right (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  norm_num

/-- On the cake, `[0, z]` is worth `1/2` to the cutter exactly when `z ∈ [1/4, 3/4]`. -/
theorem cutter_eval_zero_eq_half_iff {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    cutter.eval 0 z = 1 / 2 ↔ z ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  rw [cutter_eval_zero hz, mem_Icc]
  constructor
  · intro h
    constructor
    · by_contra hlt
      rw [not_le] at hlt
      rw [min_eq_left hlt.le, max_eq_right (by linarith)] at h
      linarith
    · by_contra hgt
      rw [not_le] at hgt
      rw [min_eq_right (by linarith), max_eq_left (by linarith)] at h
      linarith
  · rintro ⟨h1, h2⟩
    rw [min_eq_right h1, max_eq_right (by linarith)]
    norm_num

/-- **Exercise 10.1(a).** The valid answers to the cut query `cut(0, 1/2)` for the cutter
form the whole plateau `[1/4, 3/4]`. -/
theorem cutter_validCuts :
    {z ∈ Icc (0 : ℝ) 1 | cutter.eval 0 z = 1 / 2} = Icc (1 / 4) (3 / 4) := by
  ext z
  constructor
  · rintro ⟨hz, h⟩
    exact (cutter_eval_zero_eq_half_iff hz).mp h
  · intro h
    have hz : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
    exact ⟨hz, (cutter_eval_zero_eq_half_iff hz).mpr h⟩

/-- **Exercise 10.1(b).** The protocol's cut, the least valid answer, is `1/4`. -/
theorem cutter_halfCut : cutter.halfCut = 1 / 4 := by
  refine cutter.isLeast_halfCut.unique ⟨?_, ?_⟩
  · rw [cutter_validCuts]
    exact ⟨le_rfl, by norm_num⟩
  · intro z hz
    rw [cutter_validCuts] at hz
    exact hz.1

/-- **Exercise 10.1(c).** `3/4` is also a valid answer, but not the protocol's. -/
theorem threeQuarters_valid_not_halfCut :
    (3 / 4 : ℝ) ∈ {z ∈ Icc (0 : ℝ) 1 | cutter.eval 0 z = 1 / 2} ∧
      (3 / 4 : ℝ) ≠ cutter.halfCut := by
  rw [cutter_validCuts, cutter_halfCut]
  exact ⟨⟨by norm_num, le_rfl⟩, by norm_num⟩

/-! ### Concrete piece values -/

theorem cutter_Icc : cutter.measure.real (Icc 0 (1 / 4)) = 1 / 2 := by
  change (twoPiece 2 0 (1 / 4) 2 (3 / 4) 1).real _ = _
  rw [twoPiece_real_Icc]
  norm_num [max_def, min_def]

theorem cutter_Ioc : cutter.measure.real (Ioc (1 / 4) 1) = 1 / 2 := by
  change (twoPiece 2 0 (1 / 4) 2 (3 / 4) 1).real _ = _
  rw [twoPiece_real_Ioc]
  norm_num [max_def, min_def]

theorem strictChooser_Icc : strictChooser.measure.real (Icc 0 (1 / 4)) = 3 / 8 := by
  change (twoPiece (1 / 2) 0 1 1 0 (1 / 2)).real _ = _
  rw [twoPiece_real_Icc]
  norm_num [max_def, min_def]

theorem strictChooser_Ioc : strictChooser.measure.real (Ioc (1 / 4) 1) = 5 / 8 := by
  change (twoPiece (1 / 2) 0 1 1 0 (1 / 2)).real _ = _
  rw [twoPiece_real_Ioc]
  norm_num [max_def, min_def]

theorem strictChooser_eval_zero_quarter : strictChooser.eval 0 (1 / 4) = 3 / 8 := by
  change (twoPiece (1 / 2) 0 1 1 0 (1 / 2)).real _ = _
  rw [twoPiece_real_Ioc]
  norm_num [max_def, min_def]

theorem tieChooser_Icc : tieChooser.measure.real (Icc 0 (1 / 4)) = 1 / 2 := by
  change (twoPiece 4 0 (1 / 8) 1 (1 / 2) 1).real _ = _
  rw [twoPiece_real_Icc]
  norm_num [max_def, min_def]

theorem tieChooser_Ioc : tieChooser.measure.real (Ioc (1 / 4) 1) = 1 / 2 := by
  change (twoPiece 4 0 (1 / 8) 1 (1 / 2) 1).real _ = _
  rw [twoPiece_real_Ioc]
  norm_num [max_def, min_def]

theorem tieChooser_eval_zero_quarter : tieChooser.eval 0 (1 / 4) = 1 / 2 := by
  change (twoPiece 4 0 (1 / 8) 1 (1 / 2) 1).real _ = _
  rw [twoPiece_real_Ioc]
  norm_num [max_def, min_def]

/-! ### Exercise 10.2: a strict chooser -/

/-- **Exercise 10.2(a).** The cutter cuts at `1/4`; the strict chooser values `[0, 1/4]` at
`3/8 < 1/2` and takes `(1/4, 1]`, leaving `[0, 1/4]` to the cutter. -/
theorem cutAndChoose_strict :
    cutAndChoose ![cutter, strictChooser] = ![Icc 0 (1 / 4), Ioc (1 / 4) 1] := by
  have hv : ¬ (1 / 2 : ℝ) ≤ strictChooser.eval 0 (1 / 4) := by
    rw [strictChooser_eval_zero_quarter]
    norm_num
  simp only [cutAndChoose, cutAndChooseOfAnswers, Matrix.cons_val_zero, Matrix.cons_val_one,
    cutter_halfCut, hv, ite_false]

/-- **Exercise 10.2(b).** The four cross values: the cutter values its piece and the
chooser's at `1/2` and `1/2`; the chooser values them at `3/8` and `5/8`. -/
theorem strict_crossValues :
    cutter.measure.real (cutAndChoose ![cutter, strictChooser] 0) = 1 / 2 ∧
      cutter.measure.real (cutAndChoose ![cutter, strictChooser] 1) = 1 / 2 ∧
      strictChooser.measure.real (cutAndChoose ![cutter, strictChooser] 0) = 3 / 8 ∧
      strictChooser.measure.real (cutAndChoose ![cutter, strictChooser] 1) = 5 / 8 := by
  rw [cutAndChoose_strict]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨cutter_Icc, cutter_Ioc, strictChooser_Icc, strictChooser_Ioc⟩

/-- **Exercise 10.2(c).** All four envy inequalities, with `A = cutAndChoose V`:
`V₀(A₀) ≤ V₀(A₀)` is `1/2 ≤ 1/2`, `V₀(A₁) ≤ V₀(A₀)` is `1/2 ≤ 1/2`, `V₁(A₀) < V₁(A₁)` is
`3/8 < 5/8` (strict), and `V₁(A₁) ≤ V₁(A₁)` is `5/8 ≤ 5/8`. -/
theorem strict_envy_inequalities :
    let V := ![cutter, strictChooser]
    let A := cutAndChoose V
    (V 0).measure.real (A 0) ≤ (V 0).measure.real (A 0) ∧
      (V 0).measure.real (A 1) ≤ (V 0).measure.real (A 0) ∧
      (V 1).measure.real (A 0) < (V 1).measure.real (A 1) ∧
      (V 1).measure.real (A 1) ≤ (V 1).measure.real (A 1) := by
  obtain ⟨h00, h01, h10, h11⟩ := strict_crossValues
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h00, h01, h10, h11]
  norm_num

/-- **Exercise 10.2(d).** Envy-freeness, checked from the four numbers rather than from the
general theorem `cutAndChoose_isEnvyFree`. -/
theorem strict_isEnvyFree :
    IsEnvyFree ![cutter, strictChooser] (cutAndChoose ![cutter, strictChooser]) := by
  obtain ⟨h00, h01, h10, h11⟩ := strict_envy_inequalities
  intro i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10.le
  · exact h11

/-- **Exercise 10.2(e).** Proportionality from the numbers: `1/2 ≥ 1/2` and `5/8 ≥ 1/2`. -/
theorem strict_isProportional :
    IsProportional ![cutter, strictChooser] (cutAndChoose ![cutter, strictChooser]) := by
  obtain ⟨h00, -, -, h11⟩ := strict_crossValues
  intro i
  rw [Fintype.card_fin]
  fin_cases i
  · change 1 / ((2 : ℕ) : ℝ) ≤ cutter.measure.real (cutAndChoose ![cutter, strictChooser] 0)
    rw [h00]
    norm_num
  · change 1 / ((2 : ℕ) : ℝ) ≤
      strictChooser.measure.real (cutAndChoose ![cutter, strictChooser] 1)
    rw [h11]
    norm_num

/-! ### Exercise 10.3: a tied chooser -/

/-- **Exercise 10.3(a).** The tie chooser values `[0, 1/4]` at exactly `1/2`; the library's
fixed tie rule gives it `[0, 1/4]` and the cutter `(1/4, 1]`. -/
theorem cutAndChoose_tie :
    cutAndChoose ![cutter, tieChooser] = ![Ioc (1 / 4) 1, Icc 0 (1 / 4)] := by
  have hv : (1 / 2 : ℝ) ≤ tieChooser.eval 0 (1 / 4) := by
    rw [tieChooser_eval_zero_quarter]
  simp only [cutAndChoose, cutAndChooseOfAnswers, Matrix.cons_val_zero, Matrix.cons_val_one,
    cutter_halfCut, hv, ite_true]

/-- **Exercise 10.3(b).** All four cross values are `1/2`. -/
theorem tie_crossValues :
    cutter.measure.real (cutAndChoose ![cutter, tieChooser] 0) = 1 / 2 ∧
      cutter.measure.real (cutAndChoose ![cutter, tieChooser] 1) = 1 / 2 ∧
      tieChooser.measure.real (cutAndChoose ![cutter, tieChooser] 0) = 1 / 2 ∧
      tieChooser.measure.real (cutAndChoose ![cutter, tieChooser] 1) = 1 / 2 := by
  rw [cutAndChoose_tie]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨cutter_Ioc, cutter_Icc, tieChooser_Ioc, tieChooser_Icc⟩

/-- **Exercise 10.3(c).** All four envy inequalities are `1/2 ≤ 1/2`; the chooser's is an
equality, not a strict preference. -/
theorem tie_envy_inequalities :
    let V := ![cutter, tieChooser]
    let A := cutAndChoose V
    (V 0).measure.real (A 0) ≤ (V 0).measure.real (A 0) ∧
      (V 0).measure.real (A 1) ≤ (V 0).measure.real (A 0) ∧
      (V 1).measure.real (A 0) = (V 1).measure.real (A 1) ∧
      (V 1).measure.real (A 1) ≤ (V 1).measure.real (A 1) := by
  obtain ⟨h00, h01, h10, h11⟩ := tie_crossValues
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h00, h01, h10, h11]
  norm_num

/-! ### Exercise 10.4: strict versus tie -/

/-- **Exercise 10.4(a).** Giving the strict chooser the piece it did not choose creates
envy: it then holds `[0, 1/4]`, worth `3/8`, and sees `(1/4, 1]`, worth `5/8`. -/
theorem strict_swap_not_isEnvyFree :
    ¬ IsEnvyFree ![cutter, strictChooser] ![Ioc (1 / 4) 1, Icc 0 (1 / 4)] := by
  intro h
  have h10 := h 1 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h10
  rw [strictChooser_Ioc, strictChooser_Icc] at h10
  norm_num at h10

/-- **Exercise 10.4(b).** For the tie chooser either choice is envy-free: the swapped
allocation `![[0, 1/4], (1/4, 1]]` still gives every cross value `1/2`. -/
theorem tie_swap_isEnvyFree :
    IsEnvyFree ![cutter, tieChooser] ![Icc 0 (1 / 4), Ioc (1 / 4) 1] := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
      cutter_Icc, cutter_Ioc, tieChooser_Icc, tieChooser_Ioc, le_refl]

/-! ### Exercise 10.5: a different valid cut on the plateau -/

theorem strictChooser_eval_zero_threeQuarters : strictChooser.eval 0 (3 / 4) = 7 / 8 := by
  change (twoPiece (1 / 2) 0 1 1 0 (1 / 2)).real _ = _
  rw [twoPiece_real_Ioc]
  norm_num [max_def, min_def]

/-- **Exercise 10.5(a).** Had the cutter answered the valid cut `3/4`, the strict chooser
would value `[0, 3/4]` at `7/8 ≥ 1/2` and take it. -/
theorem strict_cutAt_threeQuarters :
    cutAndChooseOfAnswers (3 / 4) (strictChooser.eval 0 (3 / 4)) =
      ![Ioc (3 / 4) 1, Icc 0 (3 / 4)] := by
  have hv : (1 / 2 : ℝ) ≤ strictChooser.eval 0 (3 / 4) := by
    rw [strictChooser_eval_zero_threeQuarters]
    norm_num
  simp only [cutAndChooseOfAnswers, hv, ite_true]

/-- **Exercise 10.5(b).** That allocation differs from the protocol's: the cutter's piece
`(3/4, 1]` misses `0`, which lies in the protocol's piece `[0, 1/4]`. -/
theorem strict_cutAt_threeQuarters_ne :
    cutAndChooseOfAnswers (3 / 4) (strictChooser.eval 0 (3 / 4)) ≠
      cutAndChoose ![cutter, strictChooser] := by
  rw [strict_cutAt_threeQuarters, cutAndChoose_strict]
  intro h
  have h0 := congrFun h 0
  simp only [Matrix.cons_val_zero] at h0
  have hmem : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 4) := ⟨le_rfl, by norm_num⟩
  rw [← h0] at hmem
  exact absurd hmem.1 (by norm_num)

/-- **Exercise 10.5(c).** The alternative allocation is still envy-free: cross values
`1/2, 1/2` for the cutter and `1/8, 7/8` for the chooser. -/
theorem strict_cutAt_threeQuarters_isEnvyFree :
    IsEnvyFree ![cutter, strictChooser] ![Ioc (3 / 4) 1, Icc 0 (3 / 4)] := by
  have c0 : cutter.measure.real (Ioc (3 / 4) 1) = 1 / 2 := by
    change (twoPiece 2 0 (1 / 4) 2 (3 / 4) 1).real _ = _
    rw [twoPiece_real_Ioc]
    norm_num [max_def, min_def]
  have c1 : cutter.measure.real (Icc 0 (3 / 4)) = 1 / 2 := by
    change (twoPiece 2 0 (1 / 4) 2 (3 / 4) 1).real _ = _
    rw [twoPiece_real_Icc]
    norm_num [max_def, min_def]
  have s0 : strictChooser.measure.real (Ioc (3 / 4) 1) = 1 / 8 := by
    change (twoPiece (1 / 2) 0 1 1 0 (1 / 2)).real _ = _
    rw [twoPiece_real_Ioc]
    norm_num [max_def, min_def]
  have s1 : strictChooser.measure.real (Icc 0 (3 / 4)) = 7 / 8 := by
    change (twoPiece (1 / 2) 0 1 1 0 (1 / 2)).real _ = _
    rw [twoPiece_real_Icc]
    norm_num [max_def, min_def]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
      c0, c1, s0, s1] <;> norm_num

/-! ### Exercise 10.6: an atom defeats the prescribed cut -/

/-- The point mass at `1/2` is supported on the cake. -/
theorem atom_supported : Measure.dirac (1 / 2 : ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 := by
  have hn : (1 / 2 : ℝ) ∉ (Icc (0 : ℝ) 1)ᶜ := fun h => h ⟨by norm_num, by norm_num⟩
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator_of_notMem hn]

/-- **Exercise 10.6(a).** The point mass at `1/2` is a probability measure on the cake, yet
no interval `(0, z]` has value `1/2`: each has value `0` or `1`, so the cut query
`cut(0, 1/2)` has no answer. -/
theorem atom_no_halfCut :
    IsProbabilityMeasure (Measure.dirac (1 / 2 : ℝ)) ∧
      Measure.dirac (1 / 2 : ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ z : ℝ, (Measure.dirac (1 / 2 : ℝ)).real (Ioc 0 z) ≠ 1 / 2 := by
  refine ⟨inferInstance, atom_supported, fun z => ?_⟩
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioc]
  by_cases h : (1 / 2 : ℝ) ∈ Ioc 0 z
  · rw [Set.indicator_of_mem h]
    norm_num
  · rw [Set.indicator_of_notMem h]
    norm_num

/-- **Exercise 10.6(b).** The point mass at `1/2` is not the measure of any Robertson–Webb
valuation: those give every singleton measure zero. -/
theorem atom_not_rwValuation : ¬ ∃ V : RWValuation, V.measure = Measure.dirac (1 / 2 : ℝ) := by
  rintro ⟨V, hV⟩
  have := V.nullSingleton
  have h : V.measure {1 / 2} = 0 := NullSingletonClass.measure_singleton _
  rw [hV, Measure.dirac_apply_of_mem (mem_singleton _)] at h
  exact one_ne_zero h

end MathlibExtTest.GameTheory.FairDivision.CakeDivisionExercises
