/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RelativePositionBinaryWordsRelativePositionSelfCodingIffCloneThueMorse

/-!
# Tests for the cloned Thue–Morse characterization by relative positions

A word that starts with `a`, in which both letters occur infinitely often and which
satisfies the `2`-coding, starts `aabb`, and the `3`-cloning of the Thue–Morse word
takes relative position `3` at `a` and `-3` at `b`.

Statements from Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position
in Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 72
(`jis-2025-25.1.5-thm-72`).
-/

namespace MathlibExtTest.Combinatorics.RelativePositionBinaryWordsRelativePositionSelfCodingIffCloneThueMorse

private theorem thueMorse_zero : MetaMathlibExt.thueMorse 0 = false := by
  simp only [MetaMathlibExt.thueMorse, Nat.digits_zero, List.count_nil]
  decide

private theorem bit_one : MetaMathlibExt.thueMorse 1 = !MetaMathlibExt.thueMorse 0 :=
  MetaMathlibExt.thueMorse_double_add_one 0

private theorem thueMorse_one : MetaMathlibExt.thueMorse 1 = true := by
  rw [bit_one, thueMorse_zero, Bool.not_false]

-- A word that starts with `a`, in which both letters occur infinitely often and which
-- satisfies the `2`-coding, starts `aabb`.
example {w : ℕ → Bool} (hw : MetaMathlibExt.BothLettersInfinite w) (h₀ : w 0 = true)
    (h : ∀ n, 1 ≤ n → MetaMathlibExt.relativePosition w n =
      if w (n - 1) then ((2 : ℕ) : ℤ) else -((2 : ℕ) : ℤ)) :
    w 1 = true ∧ w 2 = false ∧ w 3 = false := by
  have heq :=
    (MetaMathlibExt.relativePosition_self_coding_iff_clone_thueMorse 2 (by decide) hw h₀).mp h
  have d1 : (1 : ℕ) / 2 = 0 := by decide
  have d2 : (2 : ℕ) / 2 = 1 := by decide
  have d3 : (3 : ℕ) / 2 = 1 := by decide
  have e1 : w 1 = true := by
    have h1 := congrFun heq 1
    simp only [d1, thueMorse_zero, Bool.not_false] at h1
    exact h1
  have e2 : w 2 = false := by
    have h2 := congrFun heq 2
    simp only [d2, thueMorse_one, Bool.not_true] at h2
    exact h2
  have e3 : w 3 = false := by
    have h3 := congrFun heq 3
    simp only [d3, thueMorse_one, Bool.not_true] at h3
    exact h3
  exact ⟨e1, e2, e3⟩

-- The `3`-cloning of Thue–Morse takes relative position `3` at `a` and `-3` at `b`.
example :
    MetaMathlibExt.relativePosition (fun i => !MetaMathlibExt.thueMorse (i / 3)) 1 = 3 ∧
    MetaMathlibExt.relativePosition (fun i => !MetaMathlibExt.thueMorse (i / 3)) 4 = -3 := by
  have hw : MetaMathlibExt.BothLettersInfinite (fun i => !MetaMathlibExt.thueMorse (i / 3)) := by
    apply MetaMathlibExt.bothLettersInfinite_iff.mpr
    intro α
    apply Set.infinite_of_forall_exists_gt
    intro N
    by_cases h : (!MetaMathlibExt.thueMorse (N + 1)) = α
    · refine ⟨(2 * (N + 1)) * 3, ?_, by omega⟩
      change (!MetaMathlibExt.thueMorse ((2 * (N + 1)) * 3 / 3)) = α
      simpa only [Nat.mul_div_cancel _ (by decide : 0 < (3 : ℕ)),
        MetaMathlibExt.thueMorse_double] using h
    · refine ⟨(2 * (N + 1) + 1) * 3, ?_, by omega⟩
      change (!MetaMathlibExt.thueMorse ((2 * (N + 1) + 1) * 3 / 3)) = α
      rw [Nat.mul_div_cancel _ (by decide : 0 < (3 : ℕ)),
        MetaMathlibExt.thueMorse_double_add_one, Bool.not_not]
      cases he : MetaMathlibExt.thueMorse (N + 1) <;> cases α <;> simp_all
  have d0 : (0 : ℕ) / 3 = 0 := by decide
  have d33 : (3 : ℕ) / 3 = 1 := by decide
  have h₀ : (fun i => !MetaMathlibExt.thueMorse (i / 3)) 0 = true := by
    simp [d0, thueMorse_zero]
  have hcode :=
    (MetaMathlibExt.relativePosition_self_coding_iff_clone_thueMorse 3 (by decide) hw h₀).mpr rfl
  have w3 : (fun i => !MetaMathlibExt.thueMorse (i / 3)) 3 = false := by
    simp [d33, thueMorse_one]
  have r1 : MetaMathlibExt.relativePosition (fun i => !MetaMathlibExt.thueMorse (i / 3)) 1 = 3 := by
    have h1 := hcode 1 (by decide)
    simp only [show (1 : ℕ) - 1 = 0 from rfl, h₀, ite_true] at h1
    simpa using h1
  have r4 : MetaMathlibExt.relativePosition (fun i => !MetaMathlibExt.thueMorse (i / 3)) 4 = -3 := by
    have h4 := hcode 4 (by decide)
    simp only [show (4 : ℕ) - 1 = 3 from rfl, w3] at h4
    simpa using h4
  exact ⟨r1, r4⟩
