/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceRainbowFreePowDiffIff
import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceCycles

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Additive.RainbowPowerDifferenceRainbowFreePowDiffIff

private def sampleColor (x : ZMod 7) : Fin 3 :=
  if x = 0 then 0 else if x = 1 ∨ x = -1 then 1 else 2

private theorem sampleColor_surjective : Function.Surjective sampleColor := by
  intro i
  fin_cases i
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩

private theorem sampleColor_rainbowFree :
    ∀ x y z : ZMod 7, x - y = z ^ (2 : ℕ) →
      ¬ (sampleColor x ≠ sampleColor y ∧ sampleColor y ≠ sampleColor z ∧
        sampleColor x ≠ sampleColor z) := by decide

private theorem sampleColor_zeroAlone :
    ∀ a : ZMod 7, sampleColor a = sampleColor 0 → a = 0 := by decide

private theorem sampleColor_negSymm :
    ∀ a : ZMod 7, sampleColor (-a) = sampleColor a := by decide

/-- On `ZMod 7`, the fourth power squared is the square. -/
private theorem sqOrbit_aux : ∀ a : ZMod 7, (a ^ 4) ^ 2 = a ^ 2 := by decide

/-- Every squaring-orbit element `a ^ 2 ^ m` on `ZMod 7` equals `a`, `a ^ 2` or `a ^ 4`. -/
private theorem sqOrbit_mem (a : ZMod 7) (m : ℕ) :
    a ^ 2 ^ m = a ∨ a ^ 2 ^ m = a ^ 2 ∨ a ^ 2 ^ m = a ^ 4 := by
  induction m with
  | zero => exact Or.inl (by simp)
  | succ m ih =>
    have h2 : (2 : ℕ) ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
    rw [h2, pow_mul]
    rcases ih with h | h | h
    · rw [h]
      exact Or.inr (Or.inl rfl)
    · rw [h, ← pow_mul]
      exact Or.inr (Or.inr (by rw [show (2 : ℕ) * 2 = 4 by decide]))
    · rw [h, sqOrbit_aux]
      exact Or.inr (Or.inl rfl)

/-- The squaring components on `ZMod 7` are monochromatic for `sampleColor`, from the bounded
orbit description above rather than from the characterization. -/
private theorem sampleColor_component :
    ∀ a b : ZMod 7, (∃ m n : ℕ, a ^ 2 ^ m = b ^ 2 ^ n) → sampleColor a = sampleColor b := by
  have hdec : ∀ a b : ZMod 7,
      (a = b ∨ a = b ^ 2 ∨ a = b ^ 4 ∨ a ^ 2 = b ∨ a ^ 2 = b ^ 2 ∨ a ^ 2 = b ^ 4 ∨
        a ^ 4 = b ∨ a ^ 4 = b ^ 2 ∨ a ^ 4 = b ^ 4) →
      sampleColor a = sampleColor b := by decide
  intro a b ⟨m, n, hmn⟩
  have ha := sqOrbit_mem a m
  have hb := sqOrbit_mem b n
  apply hdec
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at hmn
  · exact Or.inl hmn
  · exact Or.inr (Or.inl hmn)
  · exact Or.inr (Or.inr (Or.inl hmn))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hmn)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmn))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmn)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmn))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmn)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hmn)))))))

private def sampleColor3 (x : ZMod 5) : Fin 3 :=
  if x = 0 then 0 else if x = 1 ∨ x = -1 then 1 else 2

private theorem sampleColor3_surjective : Function.Surjective sampleColor3 := by
  intro i
  fin_cases i
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩

private theorem sampleColor3_rainbowFree :
    ∀ x y z : ZMod 5, x - y = z ^ (3 : ℕ) →
      ¬ (sampleColor3 x ≠ sampleColor3 y ∧ sampleColor3 y ≠ sampleColor3 z ∧
        sampleColor3 x ≠ sampleColor3 z) := by decide

private theorem sampleColor3_zeroAlone :
    ∀ a : ZMod 5, sampleColor3 a = sampleColor3 0 → a = 0 := by decide

private theorem sampleColor3_negSymm :
    ∀ a : ZMod 5, sampleColor3 (-a) = sampleColor3 a := by decide

/-- On `ZMod 5`, the cube cubed is the identity. -/
private theorem cubeOrbit_aux : ∀ a : ZMod 5, (a ^ 3) ^ 3 = a := by decide

/-- Every cubing-orbit element `a ^ 3 ^ m` on `ZMod 5` equals `a` or `a ^ 3`. -/
private theorem cubeOrbit_mem (a : ZMod 5) (m : ℕ) : a ^ 3 ^ m = a ∨ a ^ 3 ^ m = a ^ 3 := by
  induction m with
  | zero => exact Or.inl (by simp)
  | succ m ih =>
    have h3 : (3 : ℕ) ^ (m + 1) = 3 ^ m * 3 := pow_succ 3 m
    rw [h3, pow_mul]
    rcases ih with h | h
    · rw [h]
      exact Or.inr rfl
    · rw [h, cubeOrbit_aux]
      exact Or.inl rfl

/-- The cubing components on `ZMod 5` are monochromatic for `sampleColor3`, from the bounded
orbit description above rather than from the characterization. -/
private theorem sampleColor3_component :
    ∀ a b : ZMod 5, (∃ m n : ℕ, a ^ 3 ^ m = b ^ 3 ^ n) → sampleColor3 a = sampleColor3 b := by
  have hdec : ∀ a b : ZMod 5,
      (a = b ∨ a = b ^ 3 ∨ a ^ 3 = b ∨ a ^ 3 = b ^ 3) →
      sampleColor3 a = sampleColor3 b := by decide
  intro a b ⟨m, n, hmn⟩
  have ha := cubeOrbit_mem a m
  have hb := cubeOrbit_mem b n
  apply hdec
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hmn
  · exact Or.inl hmn
  · exact Or.inr (Or.inl hmn)
  · exact Or.inr (Or.inr (Or.inl hmn))
  · exact Or.inr (Or.inr (Or.inr hmn))

/-- An exact coloring of `ZMod 7` with `1` sharing the color of `0`. -/
private def badColor (x : ZMod 7) : Fin 3 :=
  if x = 0 ∨ x = 1 then 0 else if x = 2 then 1 else 2

private theorem badColor_surjective : Function.Surjective badColor := by
  intro i
  fin_cases i
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩

-- Zero is alone in its color class.
example (a : ZMod 7) (ha : sampleColor a = sampleColor 0) : a = 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := (rainbowFree_powDiff_iff 7 2 sampleColor sampleColor_surjective).mp
    sampleColor_rainbowFree
  exact h.1 a ha

-- The orbit `2 → 4 → 2` of squaring lies in one component, hence one color class.
example : sampleColor 2 = sampleColor 4 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := (rainbowFree_powDiff_iff 7 2 sampleColor sampleColor_surjective).mp
    sampleColor_rainbowFree
  exact h.2.1 2 4 ⟨1, 0, by decide⟩

-- Colors are symmetric under negation at a point moved by negation.
example : sampleColor (-3) = sampleColor 3 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := (rainbowFree_powDiff_iff 7 2 sampleColor sampleColor_surjective).mp
    sampleColor_rainbowFree
  exact h.2.2 3

-- The three conditions, proved independently above, recover rainbow-freeness.
example : ∀ x y z : ZMod 7, x - y = z ^ (2 : ℕ) →
    ¬ (sampleColor x ≠ sampleColor y ∧ sampleColor y ≠ sampleColor z ∧
      sampleColor x ≠ sampleColor z) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact (rainbowFree_powDiff_iff 7 2 sampleColor sampleColor_surjective).mpr
    ⟨sampleColor_zeroAlone, sampleColor_component, sampleColor_negSymm⟩

-- With the odd exponent `3` on `ZMod 5`, `1` and `-1 = 4` are each fixed by cubing, hence
-- lie in different components, so negation symmetry is not implied by the components.
example : sampleColor3 (-1) = sampleColor3 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := (rainbowFree_powDiff_iff 5 3 sampleColor3 sampleColor3_surjective).mp
    sampleColor3_rainbowFree
  exact h.2.2 1

-- The three independently proved conditions recover rainbow-freeness for the odd exponent.
example : ∀ x y z : ZMod 5, x - y = z ^ (3 : ℕ) →
    ¬ (sampleColor3 x ≠ sampleColor3 y ∧ sampleColor3 y ≠ sampleColor3 z ∧
      sampleColor3 x ≠ sampleColor3 z) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (rainbowFree_powDiff_iff 5 3 sampleColor3 sampleColor3_surjective).mpr
    ⟨sampleColor3_zeroAlone, sampleColor3_component, sampleColor3_negSymm⟩

-- A coloring with `1` sharing the color of `0` cannot be rainbow-free.
example : ¬ ∀ x y z : ZMod 7, x - y = z ^ (2 : ℕ) →
    ¬ (badColor x ≠ badColor y ∧ badColor y ≠ badColor z ∧
      badColor x ≠ badColor z) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro hrf
  have h := (rainbowFree_powDiff_iff 7 2 badColor badColor_surjective).mp hrf
  have h10 : badColor (1 : ZMod 7) = badColor 0 := by decide
  exact absurd (h.1 1 h10) (by decide)

end MathlibExtTest.Combinatorics.Additive.RainbowPowerDifferenceRainbowFreePowDiffIff
