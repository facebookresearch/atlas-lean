/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Combinatorics.Enumerative.KBoxReturnGF

/-! Tests for the lowest coefficients of the returns generating function. -/

open MetaMathlibExt PowerSeries

namespace MathlibExtTest.KBoxReturnGF

local notation "𝒕" => PowerSeries.C (Polynomial.X : Polynomial ℤ)
local notation "𝒙" => (PowerSeries.X : PowerSeries (Polynomial ℤ))

-- The empty path is excluded from the returns series.
example (k : ℕ) : coeff 0 (kBoxReturnGF k) = 0 := by
  simp [kBoxReturnGF]

private theorem coeff_one_returns : coeff 1 (kBoxReturnGF 1) = Polynomial.X := by
  simp [kBoxReturnGF, kBoxPaths_one_one, show skewReturns
    [SkewDyckStep.U, SkewDyckStep.U, SkewDyckStep.D, SkewDyckStep.L] = 1 by decide]

-- At size two there is one path with one return and one path with two.
example : coeff 2 (kBoxReturnGF 1) = Polynomial.X + Polynomial.X ^ 2 := by
  let G := PowerSeries.map Polynomial.C (augmentedKDyckGF 2)
  let F := kBoxReturnGF 1
  have hg₀ : coeff 0 G = 1 := by
    have hc : (augmentedKDyckPaths 2 0).card = 1 := by decide
    simp [G, PowerSeries.coeff_map, augmentedKDyckGF, hc]
  have hg₁ : coeff 1 G = 1 := by
    have hc : (augmentedKDyckPaths 2 1).card = 1 := by decide
    simp [G, PowerSeries.coeff_map, augmentedKDyckGF, hc]
  have h : (1 - 𝒕 * 𝒙 * G ^ 2) * F = 𝒕 * 𝒙 * G := by
    simpa only [pow_one] using kBoxReturnGF_eq (k := 1) (hk := le_rfl)
  rw [sub_mul, one_mul, sub_eq_iff_eq_add] at h
  have h₂ := congrArg (coeff 2) h
  have hconst : constantCoeff G = 1 := by
    rwa [← coeff_zero_eq_constantCoeff]
  have hF₀ : coeff 0 F = 0 := by simp [F, kBoxReturnGF]
  have hF₁ : coeff 1 F = Polynomial.X := coeff_one_returns
  have ha : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  simp only [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul] at h₂
  rw [PowerSeries.coeff_mul, ha] at h₂
  change coeff 2 F = _
  simpa [hconst, hg₁, hF₀, hF₁, pow_two] using h₂

end MathlibExtTest.KBoxReturnGF

namespace MathlibExtTest.KBoxReturnGF.Tailed

open SkewDyckStep

private def tailed (k : ℕ) (w : List SkewDyckStep) : Prop :=
  List.replicate (k + 1) U ++ List.replicate k D ++ [L] <:+ w

private instance (k : ℕ) (w : List SkewDyckStep) : Decidable (tailed k w) := by
  unfold tailed
  infer_instance

-- In the size-one singleton, the unique path has the required suffix.
example : ((kBoxPaths 1 1).filter (tailed 1)).card = 1 := by
  rw [kBoxPaths_one_one, Finset.filter_singleton]
  rfl

private def boxOccurrences (w : List SkewDyckStep) : ℕ :=
  w.tails.countP fun t => [U, D, L].isPrefixOf t

attribute [local irreducible] IsSkewDyckWord

-- Both size-two words have two box occurrences, but only the first is tailed.
example :
    let a := [U, U, U, D, L, D, U, U, D, L]
    let b := [U, U, U, U, D, L, D, U, D, L]
    IsSkewDyckWord a ∧ IsSkewDyckWord b ∧
      boxOccurrences a = 2 ∧ boxOccurrences b = 2 ∧
      tailed 1 a ∧ ¬ tailed 1 b := by decide +kernel

attribute [local irreducible] kBoxPaths

-- Normalize the arithmetic with the path cardinal supplied as an opaque parameter.
private theorem firstCount {c : ℕ}
    (h : ((1 + 2) * (3 - 1) + 1) * c = ((1 + 2) * (3 - 1) + 1).choose (3 - 1)) : c = 3 := by
  change 7 * c = 21 at h
  omega

private theorem secondCount {c : ℕ}
    (h : (4 - 1) * c = ((2 + 2) * (4 - 1)).choose (4 - 2)) : c = 22 := by
  change 3 * c = 66 at h
  omega

example : ((kBoxPaths 1 3).filter fun w =>
    List.replicate (1 + 1) U ++ List.replicate 1 D ++ [L] <:+ w).card = 3 :=
  firstCount (card_tailed_kBoxPaths (k := 1) (n := 3) (by decide) (by decide)).1

example : ((kBoxPaths 2 4).filter fun w =>
    List.replicate (2 + 1) U ++ List.replicate 2 D ++ [L] <:+ w).card = 22 :=
  secondCount ((card_tailed_kBoxPaths (k := 2) (n := 4) (by decide) (by decide)).2 (by decide))

end MathlibExtTest.KBoxReturnGF.Tailed

namespace MathlibExtTest.KBoxReturnGF.Structure

open SkewDyckStep

attribute [local irreducible] kBoxPaths skewDyckWords

-- Independently verify membership by supplying the word itself to the finite enumeration.
example : ∃ a : List ℕ, a.length = 2 ∧ (∀ x ∈ a, 0 < x) ∧
    [U, U, U, D, L, D, U, U, D, L] = boxWord 1 a := by
  let w : List SkewDyckStep := [U, U, U, D, L, D, U, U, D, L]
  have hw : w ∈ kBoxPaths 1 2 := by
    rw [kBoxPaths, Finset.mem_filter, skewDyckWords, Finset.mem_filter]
    refine ⟨⟨?_, by decide⟩, by decide⟩
    exact Finset.mem_image.mpr ⟨fun i : Fin w.length => w[i.val], Finset.mem_univ _,
      List.ofFn_getElem⟩
  exact (kBoxPaths_structure (k := 1) (n := 2) (by decide) (by decide)).1 w hw

-- The two positive ascents use all five up steps and satisfy the prefix condition.
example : [U, U, U, D, L, D, U, U, D, L] ∈ kBoxPaths 1 2 := by
  rw [← boxWord_one_three_two]
  have hw : IsSkewDyckWord (boxWord 1 [3, 2]) := by decide
  exact (kBoxPaths_structure (k := 1) (n := 2) (by decide) (by decide)).2 [3, 2]
    (by decide) (List.forall_mem_cons.mpr ⟨by decide, by simp⟩) (by decide) hw.2.2.2

-- Swapping the ascents preserves positivity and the sum, but fails at the first box boundary.
example : boxWord 1 [2, 3] ∉ kBoxPaths 1 2 := by
  intro hw
  rw [kBoxPaths, Finset.mem_filter, skewDyckWords, Finset.mem_filter] at hw
  have hp := hw.1.2.2.2.2
  exact (by decide : ¬ (((boxWord 1 [2, 3]).take 5).count D +
    ((boxWord 1 [2, 3]).take 5).count L ≤ ((boxWord 1 [2, 3]).take 5).count U))
    (hp 5 (by decide))

-- With a zero final ascent, the final descent is not preceded by a `U`.
example : boxWord 1 [5, 0] ∉ kBoxPaths 1 2 := by
  intro hw
  rw [kBoxPaths, Finset.mem_filter] at hw
  exact (by decide : skewFactorCount (boxFactor 1) (boxWord 1 [5, 0]) ≠ 2) hw.2

end MathlibExtTest.KBoxReturnGF.Structure
