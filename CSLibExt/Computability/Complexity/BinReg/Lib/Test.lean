/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Lib.Basic

/-!
# Comparison tests

`eqT t x y` and `leT t x y` set register `t` to `1` when register `x` equals (respectively is at
most) register `y`, and to `0` otherwise.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

open Function

/-- **Equality test.** Register `t` becomes `1` if registers `x` and `y` are equal, else `0`. -/
def eqT {R : ℕ} (t x y : Fin R) : Stmt R :=
  .ite (.lt x y) (.zero t) (.ite (.lt y x) (.zero t) (.seq (.zero t) (.inc t)))

/-- **Order test.** Register `t` becomes `1` if register `x` is at most register `y`, else
`0`. -/
def leT {R : ℕ} (t x y : Fin R) : Stmt R :=
  .ite (.lt y x) (.zero t) (.seq (.zero t) (.inc t))

/-- **Specification of `eqT`.** -/
theorem eqT_spec {R : ℕ} (t x y : Fin R) (σ : Regs R) :
    WP (eqT t x y) σ 6 (· = update σ t (if σ x = σ y then 1 else 0)) := by
  unfold eqT
  wp_apply WP.le
  · wp_apply WP.ite
    · intro h
      apply WP.zero
      have : σ x < σ y := by simpa [Cond.eval] using h
      simp [this.ne]
    · intro h
      have h1 : ¬ σ x < σ y := by simpa [Cond.eval] using h
      wp_apply WP.ite
      · intro h'
        apply WP.zero
        have : σ y < σ x := by simpa [Cond.eval] using h'
        simp [this.ne']
      · intro h'
        have h2 : ¬ σ y < σ x := by simpa [Cond.eval] using h'
        wp_apply WP.seq (WP.zero' t)
        rintro σ₁ rfl
        apply WP.inc
        have : σ x = σ y := by omega
        simp [this]
  · omega

/-- **Specification of `leT`.** -/
theorem leT_spec {R : ℕ} (t x y : Fin R) (σ : Regs R) :
    WP (leT t x y) σ 4 (· = update σ t (if σ x ≤ σ y then 1 else 0)) := by
  unfold leT
  wp_apply WP.le
  · wp_apply WP.ite
    · intro h
      apply WP.zero
      have : σ y < σ x := by simpa [Cond.eval] using h
      simp [not_le.mpr this]
    · intro h
      have h1 : ¬ σ y < σ x := by simpa [Cond.eval] using h
      wp_apply WP.seq (WP.zero' t)
      rintro σ₁ rfl
      apply WP.inc
      simp [not_lt.mp h1]
  · omega

end Cslib.Complexity.BinReg
