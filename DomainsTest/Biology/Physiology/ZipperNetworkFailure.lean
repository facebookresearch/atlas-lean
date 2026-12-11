/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.ZipperNetworkFailure
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Boundary cases for the zipper network -/

@[expose] public section

namespace ZipperNetworkTest

open ZipperNetwork

private def tips : Tips := fun _ => 4

-- The two fibers overlap in projection but stop well before the opposite grip.
example : (Bond.row 1 14).isElastin tips = true ∧ (Bond.row 1 15).isElastin tips = false ∧
    (Bond.row 2 4).isElastin tips = false ∧ (Bond.row 2 5).isElastin tips = true ∧
    (Bond.oddLink 0 0).isElastin tips = false := by decide

-- Two consecutive row bonds carry exactly one hinge, in addition to the two stretches.
example : (modes {Bond.row 1 0, Bond.row 1 1}).card = 3 := by decide

-- A pair of springs without a shared pin has no angular mode.
example : (modes {Bond.row 1 0, Bond.row 2 0}).card = 2 := by decide

private noncomputable def stretch (L : ℝ) : Position := fun v =>
  EuclideanSpace.single 0 ((v.2.val : ℝ) * L)

private theorem first_length (L : ℝ) (hL : 0 ≤ L) (i : Fin 10) :
    measure (stretch L) (.inl (.row i 0)) = L := by
  simp only [ZipperNetwork.measure, Bond.ends, stretch]
  rw [PiLp.dist_single_same, Real.dist_eq]
  norm_num [abs_of_nonneg hL]

-- An isolated elastin spring stores 6(L−1)²/2, with no spurious torsional energy.
example (L : ℝ) (hL : 0 ≤ L) :
    energy tips (stretch 1) {Bond.row 1 0} (stretch L) = 3 * (L - 1)^2 := by
  have hm : modes {Bond.row 1 0} = {Sum.inl (Bond.row 1 0)} := by decide
  have hc : coefficient tips (.inl (.row 1 0)) = 6 := by rfl
  rw [energy, hm, Finset.sum_singleton, first_length L hL, first_length 1 (by norm_num), hc]
  ring

-- A proteoglycan just at its 0.5% limit survives. Any further extension removes it.
example (L : ℝ) (hL : 0 ≤ L) : Bond.row 0 0 ∈ survivors tips (stretch 1) (stretch L)
    {Bond.row 0 0} ↔ L ≤ 201 / 200 := by
  have hr := first_length 1 (by norm_num) 0
  rw [mem_survivors_iff tips _ _ _ _ (by rw [hr]; norm_num), hr, first_length L hL]
  norm_num [Bond.threshold, Bond.isElastin]

-- The elastin failure limit of 200% strain corresponds to *three* times the rest length.
example (L : ℝ) (hL : 0 ≤ L) : Bond.row 1 0 ∈ survivors tips (stretch 1) (stretch L)
    {Bond.row 1 0} ↔ L ≤ 3 := by
  have hr := first_length 1 (by norm_num) 1
  rw [mem_survivors_iff tips _ _ _ _ (by rw [hr]; norm_num), hr, first_length L hL]
  norm_num [Bond.threshold, Bond.isElastin, tips]

-- Moving the grips leaves the ungripped top row free and shifts the right grip horizontally.
example (r p : Position) (w ε : ℝ) :
    clamp r p w ε (0, 1) = p (0, 1) ∧
    clamp r p w ε (3, 0) = r (3, 0) ∧
    clamp r p w ε (4, 20) = r (4, 20) + EuclideanSpace.single 0 (ε * w) := by
  norm_num [clamp]

-- Each horizontal row of the rectangular rest grid is straight, including at its elastin joints.
example (ts : Tips) (i : Fin 10) :
    ¬ HasRestBend ts (fun v => !₂[(v.2.val : ℝ), (v.1.val : ℝ)]) i := by
  rintro ⟨j, _, _, hturn⟩
  simp [Bond.ends] at hturn

-- Even with zero energy change, the fixed stream moves its chosen free joint. The first ten
-- trials qualify, and the unchanged start cannot be a second valid output for that same stream.
example (r p : Position) (a : Trial) (hmoved : a.proposal ≠ p a.pin.val) :
    Anneals tips r ∅ 1 (fun _ => a) p (Function.update p a.pin.val a.proposal) ∧
      ¬ Anneals tips r ∅ 1 (fun _ => a) p p := by
  have hm : modes ∅ = ∅ := by decide
  have he (z : Position) : energy tips r ∅ z = 0 := by simp [energy, hm]
  have update (z : Position) : annealTrial tips r ∅ z a =
      Function.update z a.pin.val a.proposal := by
    simp [annealTrial, he, a.draw.property.2]
  have path (n : ℕ) : annealPath tips r ∅ p (fun _ => a) (n + 1) =
      Function.update p a.pin.val a.proposal := by
    induction n with
    | zero => exact update p
    | succ n ih => rw [annealPath, ih, update, Function.update_idem]
  have good : Anneals tips r ∅ 1 (fun _ => a) p (Function.update p a.pin.val a.proposal) := by
    refine ⟨by norm_num, 10, ⟨⟨le_rfl, ?_⟩, ?_⟩, path 9⟩
    · simp [he]
    · exact fun _ hk => hk.1
  refine ⟨good, fun h => hmoved ?_⟩
  simpa using congrFun (good.deterministic h) a.pin.val

private noncomputable def freePath (u : ℝ → ℝ) (t : ℝ) : Position := stretch (1 + (u t) ^ 2)

private def width : {w : ℝ // 0 < w} := ⟨20, by norm_num⟩

private noncomputable def pathEnergy (u : ℝ → ℝ) : ℝ → ℝ :=
  loadingEnergy tips (stretch 1) {Bond.row 1 0} width (freePath u)

private theorem branch_energy (u : ℝ → ℝ) (t : ℝ) : pathEnergy u t = 3 * (u t) ^ 4 := by
  have hm : modes {Bond.row 1 0} = {Sum.inl (Bond.row 1 0)} := by decide
  have hc : coefficient tips (.inl (.row 1 0)) = 6 := by rfl
  have hl : ZipperNetwork.measure (clamp (stretch 1) (freePath u t) width.val t)
      (.inl (.row 1 0)) = 1 + (u t) ^ 2 := by
    calc
      _ = ZipperNetwork.measure (stretch (1 + (u t) ^ 2)) (.inl (.row 1 0)) := by
        norm_num [ZipperNetwork.measure, Bond.ends, clamp, freePath, stretch]
      _ = _ := first_length _ (by positivity) 1
  rw [pathEnergy, loadingEnergy, energy, hm, Finset.sum_singleton, hc, hl,
    first_length 1 (by norm_num)]
  ring

-- Two paths use the same grips, agree at both sampled configurations, and have interval
-- secant three. Their energy derivatives at the right endpoint are nevertheless 12 and 24.
example :
    let p := freePath id
    let q := freePath (fun t => t ^ 2)
    clamp (stretch 1) (p 0) width.val 0 = clamp (stretch 1) (q 0) width.val 0 ∧
    clamp (stretch 1) (p 1) width.val 1 = clamp (stretch 1) (q 1) width.val 1 ∧
    slope (pathEnergy id) 0 1 = 3 ∧ slope (pathEnergy (fun t => t ^ 2)) 0 1 = 3 ∧
    HasDerivAt (pathEnergy id) 12 1 ∧ HasDerivAt (pathEnergy (fun t => t ^ 2)) 24 1 := by
  have h₁ : pathEnergy id = fun t => 3 * t ^ 4 := funext (branch_energy id)
  have h₂ : pathEnergy (fun t => t ^ 2) = fun t => 3 * t ^ 8 := by
    funext t
    rw [branch_energy]
    ring
  refine ⟨by simp [freePath], by simp [freePath], ?_, ?_, ?_, ?_⟩
  · rw [slope_def_field, h₁]
    norm_num
  · rw [slope_def_field, h₂]
    norm_num
  · rw [h₁]
    exact (((hasDerivAt_id (1 : ℝ)).fun_pow 4).const_mul (3 : ℝ)).congr_deriv (by norm_num)
  · rw [h₂]
    exact (((hasDerivAt_id (1 : ℝ)).fun_pow 8).const_mul (3 : ℝ)).congr_deriv (by norm_num)

end ZipperNetworkTest
