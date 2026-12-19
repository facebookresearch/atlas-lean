/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.PeresWinklerCensoring
import Mathlib.Tactic

/-! # Censoring two interacting spins -/

open Finset Matrix StatMech.Probability
open MathlibExt.Probability.HeatBathCensoring
open MathlibExt.Probability.MarkovMixing (tvDist)
open scoped NNReal
namespace MathlibExtTest.PeresWinklerCensoring
noncomputable section
private abbrev S := Bool × Bool
private def eqm (x : S) : ℝ≥0 := if x.1 = x.2 then 3 / 8 else 1 / 8
private def key (i : Bool) (x : S) := if i then x.1 else x.2
private def raw (i : Bool) (x y : S) : ℕ :=
  if key i y = key i x then if y.1 = y.2 then 3 else 1 else 0
private def plus (x : S) : ℝ≥0 := if x = (true, true) then 1 else 0
private def other (x : S) : ℝ≥0 := if x.2 then 1 / 2 else 0
private lemma pos (x : S) : 0 < eqm x := by unfold eqm; split_ifs <;> norm_num
private lemma norm : ∑ x, eqm x = 1 := by norm_num [eqm, Fintype.sum_prod_type, Fintype.sum_bool]
private lemma entry (i : Bool) (x y : S) : kernel eqm (key i) x y = (raw i x y : ℝ≥0) / 4 := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  cases i <;> cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [kernel, raw, eqm, key, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]

-- Exhaustion of all upper sets certifies the actual conditional rows are attractive,
-- rather than treating this as an assumption about a toy transition matrix.
private lemma attractive : Attractive eqm key := by
  have cert : ∀ (i : Bool) (x y : S), x ≤ y → ∀ U : Finset S,
      (∀ a b, a ≤ b → a ∈ U → b ∈ U) → (∑ z ∈ U, raw i x z) ≤ ∑ z ∈ U, raw i y z := by
    decide +kernel
  intro i x y xy U up
  simp_rw [entry]; rw [← sum_div, ← sum_div]; apply div_le_div_of_nonneg_right _ zero_le
  exact_mod_cast cert i x y xy U (fun _ _ h ↦ up h)
private lemma chain : ∀ (i : Bool) (x y : S), key i x = key i y → x ≤ y ∨ y ≤ x := by decide +kernel
private lemma plus_up : Monotone (fun x ↦ plus x / eqm x) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [plus, eqm, Prod.le_def] at * <;>
    exact (by decide : ¬ true ≤ false) h
private def dist (p : S → ℝ≥0) := tvDist (fun x ↦ (p x : ℝ)) (fun x ↦ (eqm x : ℝ))

-- Deleting the *first* update still permits the second. The two nonempty scans
-- are genuinely compared; extra updates strictly improve the top-start law.
example : StochasticDom (scan eqm key [false, true] plus) (scan eqm key [true] plus) ∧
    dist (scan eqm key [false, true] plus) = 1 / 4 ∧ dist (scan eqm key [true] plus) = 1 / 2 := by
  have h := censor pos norm (p := plus) (by simp [plus]) plus_up attractive chain
    (show [true].Sublist [false, true] by decide)
  refine ⟨h.1, ?_, ?_⟩ <;>
    norm_num [dist, tvDist, scan, List.foldl, vecMul, dotProduct, entry, raw, eqm, plus, key,
      Fintype.sum_prod_type, Fintype.sum_bool]

-- Same attractive system, but a non-monotone starting density: deleting that
-- very same update now reaches equilibrium exactly, while the full scan misses it.
example : (¬ Monotone (fun x ↦ other x / eqm x)) ∧
    dist (scan eqm key [false, true] other) = 1 / 4 ∧ scan eqm key [true] other = eqm := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; have e := h (show (false, true) ≤ (true, true) by decide)
    have eR : ((other (false, true) : ℝ) / eqm (false, true)) ≤
        (other (true, true) : ℝ) / eqm (true, true) := by exact_mod_cast e
    norm_num [other, eqm] at eR
  · norm_num [dist, tvDist, scan, List.foldl, vecMul, dotProduct, entry, raw, eqm, other, key,
      Fintype.sum_prod_type, Fintype.sum_bool]
  · funext x; rcases x with ⟨a, b⟩; cases a <;> cases b <;>
      norm_num [scan, List.foldl, vecMul, dotProduct, entry, raw, eqm, other, key,
        Fintype.sum_prod_type, Fintype.sum_bool]
-- A normalized equilibrium may still assign a whole fiber mass zero. With the identity
-- key, the {true} row then vanishes and the update loses the unit of mass started there.
private def point (v x : Bool) : ℝ≥0 := if x = v then 1 else 0
example : (∑ x, point false x) = 1 ∧ point true true = 1 ∧
    (∑ y, kernel (point false) id true y) = 0 ∧
    (point true ᵥ* kernel (point false) id) true = 0 := by
  norm_num [kernel, point, Matrix.vecMul, dotProduct, sum_filter, Fintype.sum_bool]

-- An independent fair choice of scan order: compare the unconditional laws,
-- not just the average of two deterministic TV bounds. With both updates the
-- two errors partially cancel under mixing of schedule laws.
private def mixed (drop : Bool) (x : S) : ℝ≥0 :=
  ∑ i : Bool, (1 / 2 : ℝ≥0) * scan eqm key (if drop then [i] else [!i, i]) plus x
example : StochasticDom (mixed false) (mixed true) ∧
    dist (mixed false) = 3 / 16 ∧ dist (mixed true) = 3 / 8 := by
  have h := censor_mixture (fun _ : Bool ↦ (1 / 2 : ℝ≥0)) (by norm_num [Fintype.sum_bool])
    pos norm (p := plus) (by simp [plus]) plus_up attractive chain (fun i ↦ [i]) (fun i ↦ [!i, i])
    (fun i ↦ List.Sublist.cons _ (List.Sublist.refl _))
  refine ⟨h.1, ?_, ?_⟩ <;>
    norm_num [mixed, dist, tvDist, scan, List.foldl, vecMul, dotProduct, entry, raw, eqm, plus,
      key, Fintype.sum_prod_type, Fintype.sum_bool]

-- A constrained one-site system: spin 1 is forbidden, yet conditioning is
-- resampling on the two allowed states, not on all three ambient spin values.
private abbrev allowed : Set (Unit → Fin 3) := {x | x () ≠ 1}
private abbrev Allowed := ↥allowed
private abbrev site := offSite (X := allowed)
private def hi : Allowed := ⟨fun _ ↦ 2, by decide⟩
private lemma greatest (x : Allowed) : x ≤ hi := fun _ ↦ Fin.le_last _
private lemma mask (x y : Allowed) (i : Unit) : site i x = site i y := by
  funext j; have h : j = i := Subsingleton.elim _ _; simp [site, offSite, h]
example (ρ : Allowed → ℝ≥0) (pos : ∀ x, 0 < ρ x) (norm : ∑ x, ρ x = 1) :
    let d (x : Allowed) : ℝ≥0 := if x = hi then 1 else 0
    scan ρ site [()] d = ρ ∧ StochasticDom ρ d := by
  classical
  intro d
  have row (x y : Allowed) (i : Unit) : kernel ρ (site i) x y = ρ y := by
    have eq : univ.filter (fun z ↦ site i z = site i x) = univ :=
      filter_true_of_mem fun z _ ↦ mask z x i
    simp only [kernel, of_apply, ite_eq_left (mask y x i), eq, norm, div_one]
  have attr : Attractive ρ site := by
    intro i x y _ U _; simp only [row]; exact le_rfl
  have eq : scan ρ site [()] d = ρ := by
    funext y; simp [scan, vecMul, dotProduct, row, List.foldl, d, ite_mul]
  have h := from_top (X := allowed) hi greatest ρ pos norm attr
    (show ([] : List Unit).Sublist [()] by decide)
  exact ⟨eq, eq ▸ h.1⟩

end
end MathlibExtTest.PeresWinklerCensoring
