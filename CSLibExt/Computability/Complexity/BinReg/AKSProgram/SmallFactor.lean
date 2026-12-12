/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Lib.DivMod
public import CSLibExt.Computability.Complexity.BinReg.Lib.Test
public import CSLibExt.Computability.Complexity.BinReg.AKSProgram.Model

/-!
# The small-factor test

`sfProg` runs the small-factor test `smallFactorRef`, in its divisibility form
`smallFactorRef_eq`.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

open Function Cslib.Algorithms.Lean.AKS.Ref Cslib.Complexity.BinReg.AKSModel

/-- **The small-factor test.** Register `101` becomes nonzero exactly when
`smallFactorRef n r` holds, for `n` and `r` in registers `96` and `97`; registers `96` to `127`
may be clobbered. -/
def sfProg : Stmt 128 :=
  .seq (.sub 98 96 1) (.seq (.ite (.lt 97 98) (.copy 98 97) skip) (.seq (.sub 99 98 1)
  (.seq (.zero 100) (.seq (.inc 100) (.seq (.inc 100) (.seq (.zero 101) (forLoop 0 1 99
    (.seq (.copy 120 96) (.seq (.copy 121 100) (.seq divModProg (.seq (eqT 102 123 0)
      (.seq (.add 101 101 102) (.inc 100)))))))))))))

/-- **Specification of `sfProg`.** -/
theorem sf_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : σ 96 < 2 ^ K) (hr : σ 97 ≤ K) :
    WP sfProg σ (60 * (K + 1) ^ 2) fun σ' =>
      decide (σ' 101 ≠ 0) = smallFactorRef (σ 96) (σ 97) ∧ Frame 96 σ σ' := by
  set f : ℕ → Bool := fun a => σ 96 % a == 0 with hfdef
  wp_apply WP.le
  · wp_apply WP.seq (WP.sub' 98 96 1)
    rintro σ₁ rfl
    norm_regs
    wp_apply WP.seq (P := fun τ => Consts τ ∧ Frame 96 σ τ ∧ τ 96 = σ 96 ∧ τ 97 = σ 97 ∧
      τ 98 = min (σ 97) (σ 96 - 1))
    · wp_apply WP.ite
      · intro h
        apply WP.copy
        have : σ 97 < σ 96 - 1 := by simpa [Cond.eval, hc.2] using h
        refine ⟨by simpa using hc, by simp, by simp, by simp, ?_⟩
        simp
        omega
      · intro h
        apply WP.skip
        have : ¬ σ 97 < σ 96 - 1 := by simpa [Cond.eval, hc.2] using h
        refine ⟨by simpa using hc, by simp, by simp, by simp, ?_⟩
        simp [hc.2]
        omega
    · rintro τ₀ ⟨h1, h2, h3, h4, h5⟩
      wp_apply WP.seq (WP.sub' 99 98 1)
      rintro σ₂ rfl
      wp_apply WP.seq (WP.zero' 100)
      rintro σ₃ rfl
      wp_apply WP.seq (WP.inc' 100)
      rintro σ₄ rfl
      wp_apply WP.seq (WP.inc' 100)
      rintro σ₅ rfl
      wp_apply WP.seq (WP.zero' 101)
      rintro σ₆ rfl
      norm_regs
      wp_apply WP.forLoop' (by decide) (by decide)
        (fun (p : ℕ × Bool) τ => Consts τ ∧ Frame 96 σ τ ∧ τ 96 = σ 96 ∧
          τ 100 = p.1 ∧ decide (τ 101 ≠ 0) = p.2)
        (anyStep f) _ K (a := (2, false))
      · rintro p τ v ⟨g1, g2, g3, g4, g5⟩
        simp_all
      · intro i hi τ
        rw [anyStep_iterate]
        rintro ⟨g1, g2, g3, g4, g5⟩ hz ho hpos
        dsimp only at g4 g5
        wp_apply WP.seq (WP.copy' 120 96)
        rintro τ₁ rfl
        wp_apply WP.seq (WP.copy' 121 100)
        rintro τ₂ rfl
        norm_regs
        wp_apply WP.seq (divMod_spec (K := K) (by simpa using g1) (by simp [g4]) (by simpa [g3]))
        rintro τ₃ ⟨-, hd3, hf3⟩
        norm_regs at hd3
        have hc3 : Consts τ₃ := hf3.consts (by norm_num) (by simpa using g1)
        have hF3 : Frame 96 σ τ₃ := Frame.trans_mono (by simpa using g2) hf3 (by norm_num)
        unfold Frame at hf3
        wp_apply WP.seq (eqT_spec 102 123 0 _)
        rintro τ₄ rfl
        wp_apply WP.seq (WP.add' 101 101 102)
        rintro τ₅ rfl
        apply WP.inc
        norm_regs
        have e101 : τ₃ 101 = τ 101 := by simp [hf3]
        have e123 : τ₃ 123 = σ 96 % (2 + i) := by rw [hd3, g3, g4]
        refine ⟨⟨by simpa using hc3, by simpa using hF3, by simp [hf3, g3], ?_, ?_⟩,
          ?_, ?_, ?_⟩
        · simp [hf3, g4, anyStep]
        · simp only [anyStep, e101, e123, hc3.1]
          rw [← g5, hfdef]
          by_cases h0 : τ 101 = 0 <;> by_cases hb : σ 96 % (2 + i) = 0 <;> simp [h0, hb]
        · simp [hf3]
        · exact hc3.1
        · exact hc3.2
      · refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simp, by simp⟩
      · simp [h1.1]
      · simp [h1.2]
      · simp [h1.2, h5]
        omega
      · rintro σ' ⟨_, hF, -, -, g5⟩ - -
        refine ⟨?_, hF⟩
        norm_regs at g5
        rw [g5, anyStep_iterate, smallFactorRef_eq, h5, h1.2]
        simp [hfdef]
  · ring_nf
    omega
end Cslib.Complexity.BinReg
