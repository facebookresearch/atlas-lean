/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.AP.Three.RothZModFour

open AdditiveCombinatorics
open MathlibExt.Combinatorics.Additive.GowersNorm (apCountThree)

/-- Dimension zero has one point and one progression. The nonempty-set bound applies. -/
private theorem dimensionZero :
    Real.exp (-8192) ≤
      (apCountThree (fun _ : Fin 0 → ZMod 4 => 1) (fun _ => 1) (fun _ => 1)).re := by
  have hne : (Finset.univ : Finset (Fin 0 → ZMod 4)).Nonempty := ⟨0, Finset.mem_univ _⟩
  have hIndicator :
      ((Finset.univ : Finset (Fin 0 → ZMod 4)) : Set (Fin 0 → ZMod 4)).indicator (fun _ => (1 : ℂ)) =
        fun _ => 1 := by
    funext x
    simp only [Set.indicator_of_mem, Finset.mem_coe, Finset.mem_univ]
  simpa only [Finset.dens_univ, NNRat.cast_one, inv_one, Real.log_one, add_zero, mul_one,
    hIndicator] using exp_log_inv_dens_le_re_apCountThree_zmod_four Finset.univ hne

/-- Singletons in sufficiently high dimension enter the small-density range of Sanders's bound. -/
private theorem smallSingleton :
    ∃ n : ℕ,
      let A : Finset (Fin n → ZMod 4) := {0}
      let f := (A : Set (Fin n → ZMod 4)).indicator (fun _ => (1 : ℂ))
      0 < (apCountThree f f f).re := by
  obtain ⟨C, _, α₀, hα₀, hbound⟩ := exists_exp_le_re_apCountThree_zmod_four
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hα₀ (show (1 / 4 : ℝ) < 1 by norm_num)
  let A : Finset (Fin n → ZMod 4) := {0}
  have hA : A.Nonempty := Finset.singleton_nonempty _
  have hdens : (A.dens : ℝ) = (1 / 4 : ℝ) ^ n := by
    simp [A, Finset.dens, ZMod.card]
  exact ⟨n, (Real.exp_pos _).trans_le (hbound A hA (hdens.trans_le hn.le))⟩

/-- With a step of order two, the endpoints agree and the middle term differs. -/
private theorem twoCycle :
    ¬ ThreeAPFree (({0, 2} : Finset (ZMod 4)) : Set (ZMod 4)) := by
  intro h
  have h0 : (0 : ZMod 4) ∈ ({0, 2} : Finset (ZMod 4)) := by decide
  have h2 : (2 : ZMod 4) ∈ ({0, 2} : Finset (ZMod 4)) := by decide
  exact (by decide : (0 : ZMod 4) ≠ 2) (h h0 h2 h0 (by decide))

/-- A singleton in `ℤ/4ℤ` contributes a single ordered pair out of sixteen. -/
private theorem singletonCount :
    let A : Finset (ZMod 4) := {0}
    let f := (A : Set (ZMod 4)).indicator (fun _ => (1 : ℂ))
    (apCountThree f f f).re = 1 / 16 := by
  have hA : ThreeAPFree (({0} : Finset (ZMod 4)) : Set (ZMod 4)) := by simp
  dsimp only
  rw [hA.re_apCountThree_indicator]
  norm_num [Finset.dens_singleton, ZMod.card]

/-- The exponential bound would fail on the empty set. -/
private theorem emptyCountBoundFails :
    let A : Finset (Fin 0 → ZMod 4) := ∅
    let f := (A : Set (Fin 0 → ZMod 4)).indicator (fun _ => (1 : ℂ))
    ¬ Real.exp (-(8192 * (1 + Real.log (A.dens : ℝ)⁻¹))) ≤ (apCountThree f f f).re := by
  have hFree : ThreeAPFree ((∅ : Finset (Fin 0 → ZMod 4)) : Set (Fin 0 → ZMod 4)) := by simp
  have hCount := hFree.re_apCountThree_indicator
  dsimp only at hCount ⊢
  rw [hCount]
  simp only [Finset.dens_empty, NNRat.cast_zero, zero_div, not_le]
  exact Real.exp_pos _
