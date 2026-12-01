/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.LeastSquares
public import CSLibExt.MachineLearning.Regression.NuSVR

/-!
# Linear ν-support vector regression for cell-type deconvolution

The inputs are a standardized bulk expression profile `m` and a standardized signature matrix
`B`, indexed by gene first (the transpose of the cell-by-gene matrix in the mixture equation).
The fit uses unrestricted slopes and an unpenalized intercept. Only the slopes enter the
reported relative cell fractions. The final selection compares successful
fits for the three candidate values using squared reconstruction error, which has the same
ordering as RMSE for a fixed positive gene count. Signature construction and input
standardization are not part of the optimization problem.

Newman, Liu, Green, Gentles, Feng, Xu, Hoang, Diehn and Alizadeh, “Robust enumeration of cell
subsets from tissue expression profiles”, Nature Methods 12 (2015), 453–457, Online Methods,
“Deconvolution model” and “Support vector regression (SVR)”, doi:10.1038/nmeth.3337.
The optimization convention is that of Schölkopf, Smola, Williamson and Bartlett,
“New support vector algorithms”, Neural Computation 12 (2000), 1207–1245.
-/

@[expose] public section

namespace Domains.Biology.Omics.NuSVRDeconvolution

open Finset Set Cslib.MachineLearning.NuSVR

noncomputable section

variable {G K : ℕ}

/-- CIBERSORT's relative cell fractions: clip the slopes at zero and divide by their sum.
There is no estimate if no positive coefficient survives clipping. -/
def fractions (w : Fin K → ℝ) : Option (Fin K → ℝ) :=
  let s := ∑ k, max (w k) 0
  if 0 < s then some (fun k ↦ max (w k) 0 / s) else none

/-- A failed estimate is precisely an all-nonpositive fit. -/
theorem fractions_eq_none_iff (w : Fin K → ℝ) : fractions w = none ↔ ∀ k, w k ≤ 0 := by
  have hs := sum_pos_iff_of_nonneg (s := Finset.univ) (fun k _ ↦ le_max_right (w k) 0)
  simp [fractions, hs]

/-- Every returned estimate is a probability vector, including when some types are clipped. -/
theorem fractions_nonneg_sum_one {w p : Fin K → ℝ} (hp : fractions w = some p) :
    (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 := by
  simp only [fractions] at hp
  split at hp
  · rename_i hs
    cases hp
    refine ⟨fun k ↦ div_nonneg (le_max_right ..) hs.le, ?_⟩
    simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ hs.ne']
  · contradiction

/-- Multiplying all slopes by the same positive factor preserves success, failure and fractions. -/
theorem fractions_pos_smul (w : Fin K → ℝ) {c : ℝ} (hc : 0 < c) :
    fractions (c • w) = fractions w := by
  have h (k : Fin K) : max ((c • w) k) 0 = c * max (w k) 0 := by
    simp [mul_max_of_nonneg _ _ hc.le, smul_eq_mul]
  simp only [fractions, h, ← mul_sum, mul_pos_iff_of_pos_left hc, mul_div_mul_left _ _ hc.ne']

/-- Reconstruction error for reported fractions: the squared discrepancies from the mixture
`p × B`, without the SVR intercept. For `G > 0` its ordering is the ordering of RMSE. -/
def reconstructionError (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (p : Fin K → ℝ) : ℝ :=
  Cslib.MachineLearning.LeastSquares.rss (Matrix.of B) m p

/-- Choose the available candidate with lower score, preferring the left on ties. -/
def better {α : Type*} (score : α → ℝ) : Option α → Option α → Option α :=
  Option.merge fun a b ↦ if score a ≤ score b then a else b

private theorem better_spec {α : Type*} (score : α → ℝ) (p q : Option α) :
    (better score p q = none ↔ p = none ∧ q = none) ∧
      ∀ r, better score p q = some r → (some r = p ∨ some r = q) ∧
        ∀ s, (some s = p ∨ some s = q) → score r ≤ score s := by
  cases p <;> cases q <;> simp [better, Option.merge]
  split <;> simp [*]
  linarith

/-- Select the relative fractions with smallest reconstruction error among the fitted slopes
at ν = 1/4, 1/2 and 3/4, in that order. Failed fits are ignored; earlier fits win ties. -/
def selectFractions (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (slopes : ℝ → Fin K → ℝ) :
    Option (Fin K → ℝ) :=
  let best := better (reconstructionError B m)
  best (fractions (slopes (1 / 4))) (best (fractions (slopes (1 / 2))) (fractions (slopes (3 / 4))))

/-- Selection fails exactly when all three fits have no positive slope. -/
theorem selectFractions_eq_none_iff (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ)
    (w : ℝ → Fin K → ℝ) : selectFractions B m w = none ↔ (∀ k, w (1 / 4) k ≤ 0) ∧
      (∀ k, w (1 / 2) k ≤ 0) ∧ (∀ k, w (3 / 4) k ≤ 0) := by
  simp only [selectFractions, (better_spec _ _ _).1, fractions_eq_none_iff]

/-- A selected estimate comes from one of the three fits and scores no worse than any
successful candidate. -/
theorem selectFractions_spec (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (w : ℝ → Fin K → ℝ)
    {p : Fin K → ℝ} (hp : selectFractions B m w = some p) :
    (∃ ν ∈ ({1 / 4, 1 / 2, 3 / 4} : Finset ℝ), fractions (w ν) = some p) ∧
      ∀ ν ∈ ({1 / 4, 1 / 2, 3 / 4} : Finset ℝ), ∀ q, fractions (w ν) = some q →
        reconstructionError B m p ≤ reconstructionError B m q := by
  classical
  let f := reconstructionError B m
  let u := fractions (w (1 / 4))
  let v := fractions (w (1 / 2))
  let t := fractions (w (3 / 4))
  change better f u (better f v t) = some p at hp
  have ⟨hsrc, hmin⟩ := (better_spec f u _).2 p hp
  have hvt := better_spec f v t
  constructor
  · rcases hsrc with hu | h
    · exact ⟨1 / 4, by simp, hu.symm⟩
    · rcases (hvt.2 p h.symm).1 with hv | ht
      · exact ⟨1 / 2, by simp, hv.symm⟩
      · exact ⟨3 / 4, by simp, ht.symm⟩
  · intro ν hν q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hν
    rcases hν with rfl | rfl | rfl
    · exact hmin q (Or.inl hq.symm)
    all_goals
      cases h : better f v t with
      | none => simp_all [u, v, t]
      | some r =>
        apply (hmin r (Or.inr h.symm)).trans
        apply (hvt.2 r h).2
        first | exact Or.inl hq.symm | exact Or.inr hq.symm

/-- CIBERSORT relative-mode estimator for **already standardized** expression data. Before
calling this estimator, standardize the response across genes, and use one common mean and
one common standard deviation across *all* entries of the signature matrix, not per column.
This function does not perform either transformation. It chooses an actual ν-SVR optimum for
each of the three candidate values and selects the successful fractions of least reconstruction
error (or returns `none` if every optimal slope vector is nonpositive). -/
def deconvolve (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (C : ℝ) (hG : 0 < G) (hC : 0 < C) :
    Option (Fin K → ℝ) :=
  selectFractions B m fun ν ↦
    if hν : 0 < ν then (exists_optimal_fit B m hG hC hν).choose.1 else 0

/-- Any choice of optimal fits at the three candidate values gives the same deconvolution,
even if the chosen intercepts or half-widths differ. No conditions are imposed elsewhere. -/
theorem deconvolve_eq_selectFractions (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (C : ℝ)
    (hG : 0 < G) (hC : 0 < C) (x : ℝ → Fit K)
    (hx : ∀ ν ∈ ({1 / 4, 1 / 2, 3 / 4} : Finset ℝ), 0 ≤ (x ν).2.2 ∧
      IsMinOn (reducedObjective B m C ν) {y | 0 ≤ y.2.2} (x ν)) :
    deconvolve B m C hG hC = selectFractions B m (fun ν ↦ (x ν).1) := by
  let w (ν : ℝ) : Fin K → ℝ :=
    if h : 0 < ν then (exists_optimal_fit B m hG hC h).choose.1 else 0
  have hw (ν : ℝ) (h : 0 < ν) (hν : ν ∈ ({1 / 4, 1 / 2, 3 / 4} : Finset ℝ)) :
      w ν = (x ν).1 := by
    dsimp only [w]
    rw [dite_eq_left h]
    obtain ⟨he, hm⟩ := (exists_optimal_fit B m hG hC h).choose_spec
    exact optimal_slopes_unique hC.le he (hx ν hν).1 hm (hx ν hν).2
  change selectFractions B m w = _
  unfold selectFractions
  rw [hw (1 / 4) (by norm_num) (by simp), hw (1 / 2) (by norm_num) (by simp),
    hw (3 / 4) (by norm_num) (by simp)]

end

end Domains.Biology.Omics.NuSVRDeconvolution
