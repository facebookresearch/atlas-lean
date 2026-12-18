/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **Optimal three-phase rounding allows nonuniform gaps, but none outside a sharp band.**
Three copies of the same fractional part are each rounded up when a common uniform circular
phase lands in an interval of that length. Its three starting offsets have cyclic gaps with
ordered sizes $a\le b\le c$, nonnegative and summing to one. Use the unweighted average. By
complement symmetry write $p$ for the smaller of the fractional part and its complement, so
$0\le p\le1/2$. Every design has some variance at least $1/36$. All variances are at most $1/36$
precisely when each gap lies between $2/9$ and $4/9$, inclusively. Thus equal spacing is
sufficient but not necessary, and neither the smallest-gap nor the largest-gap test alone
characterizes the optimal designs.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §24.1.1, p. 478, uses squared distortion in scalar quantization.
Proved here: the entire worst-variance minimizing region for three phase offsets.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_phase_rounding_band (a b c : ℝ) (ordered : 0 ≤ a ∧ a ≤ b ∧ b ≤ c)
    (unit : a + b + c = 1) :
    let cap:=min c (1-c)
    let V:=fun p : ℝ => p/3+2/9*(max 0 (p-a)+max 0 (p-b)+max 0 (p-cap))-p^2
    1/36≤V (1/6) ∧ ((∀ p∈Icc (0:ℝ) (1/2),V p≤1/36) ↔ 2/9≤a ∧ c≤4/9) := by
  intro cap V; obtain ⟨an,ab,bc⟩:=ordered
  have base p := le_max_left (0:ℝ) p; have arm p := le_max_right (0:ℝ) p
  constructor
  · dsimp only [V]; linarith only [base (1/6-a),base (1/6-b),base (1/6-cap)]
  · constructor
    · intro all; have l:=all (5/18) (by constructor <;> norm_num)
      have r:=all (7/18) (by constructor <;> norm_num)
      dsimp only [V] at l r; constructor
      · linarith only [l,arm (5/18-a),base (5/18-b),base (5/18-cap)]
      · linarith only [r,arm (7/18-a),arm (7/18-b),base (7/18-cap),unit]
    · rintro ⟨low,high⟩ p hp; have eq : cap=c := min_eq_left (by linarith only [high])
      dsimp only [V]; rw [eq]; rcases le_or_gt p a with pa|pa
      · rw [max_eq_left (by linarith : p-a≤0),max_eq_left (by linarith : p-b≤0),
          max_eq_left (by linarith : p-c≤0)]; nlinarith only [sq_nonneg (p-1/6)]
      · rw [max_eq_right (by linarith : 0≤p-a)]; rcases le_or_gt p b with pb|pb
        · rw [max_eq_left (by linarith : p-b≤0),max_eq_left (by linarith : p-c≤0)]
          nlinarith only [low,sq_nonneg (p-5/18)]
        · rw [max_eq_right (by linarith : 0≤p-b)]; rcases le_or_gt p c with pc|pc
          · rw [max_eq_left (by linarith : p-c≤0)]
            nlinarith only [unit,high,sq_nonneg (p-7/18)]
          · rw [max_eq_right (by linarith : 0≤p-c)]
            nlinarith only [unit,sq_nonneg (p-1/2)]

end InformationTheory
