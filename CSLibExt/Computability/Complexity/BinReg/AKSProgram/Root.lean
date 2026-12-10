/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Lib.Pow
public import CSLibExt.Computability.Complexity.BinReg.Lib.Test
public import CSLibExt.Computability.Complexity.BinReg.AKSProgram.Model

/-!
# Integer roots and the perfect-power test

`rootProg` computes integer roots by binary search (`rootSearch`), and `ppProg` runs the
perfect-power test `perfectPowerRef`.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

open Function Cslib.Algorithms.Lean.AKS.Ref Cslib.Complexity.BinReg.AKSModel

/-- **Integer roots by binary search.** Register `107` becomes
`rootSearch n b fuel 0 (n + 1)` for `n, b, fuel` in registers `104, 105, 106`; registers `104` to
`127` may be clobbered. -/
def rootProg : Stmt 128 :=
  .seq (.zero 107) (.seq (.copy 108 104) (.seq (.inc 108) (forLoop 0 1 106
    (.seq (.copy 109 107) (.seq (.inc 109) (.ite (.lt 109 108)
      (.seq (.add 110 107 108) (.seq (.half 110) (.seq (.copy 112 110) (.seq (.copy 113 105)
        (.seq powProg (.ite (.lt 104 114) (.copy 108 110) (.copy 107 110)))))))
      skip))))))

/-- **Specification of `rootProg`.** -/
theorem root_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : σ 104 < 2 ^ K) (hb : σ 105 ≤ K)
    (hf : σ 106 ≤ K) :
    WP rootProg σ (40 * (K + 1) ^ 3) fun σ' =>
      σ' 107 = rootSearch (σ 104) (σ 105) (σ 106) 0 (σ 104 + 1) ∧ Frame 104 σ σ' := by
  apply WP.le
  · apply WP.seq (WP.zero' 107)
    rintro σ₁ rfl
    apply WP.seq (WP.copy' 108 104)
    rintro σ₂ rfl
    apply WP.seq (WP.inc' 108)
    rintro σ₃ rfl
    norm_regs
    apply WP.forLoop' (by decide) (by decide)
      (fun (p : ℕ × ℕ) τ => Consts τ ∧ Frame 104 σ τ ∧ τ 104 = σ 104 ∧ τ 105 = σ 105 ∧
        τ 107 = p.1 ∧ τ 108 = p.2 ∧ p.1 < p.2 ∧ p.2 ≤ σ 104 + 1)
      (rootStep (σ 104) (σ 105)) _ K (a := (0, σ 104 + 1))
    · rintro p τ v ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      simp_all
    · intro i _ τ
      generalize (rootStep (σ 104) (σ 105))^[i] (0, σ 104 + 1) = p
      obtain ⟨lo, hi⟩ := p
      rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ hz ho hpos
      dsimp only at h5 h6 h7 h8
      apply WP.seq (WP.copy' 109 107)
      rintro τ₁ rfl
      apply WP.seq (WP.inc' 109)
      rintro τ₂ rfl
      norm_regs
      apply WP.ite
      · intro hlt
        have hlt' : lo + 1 < hi := by simpa [Cond.eval, h5, h6] using hlt
        apply WP.seq (WP.add' 110 107 108)
        rintro τ₃ rfl
        apply WP.seq (WP.half' 110)
        rintro τ₄ rfl
        apply WP.seq (WP.copy' 112 110)
        rintro τ₅ rfl
        apply WP.seq (WP.copy' 113 105)
        rintro τ₆ rfl
        norm_regs
        apply WP.seq (pow_spec (K := K) (E := K) (by simpa using h1) ?_ ?_)
        · rintro τ₇ ⟨hp, hf7⟩
          norm_regs at hp
          have hc7 : Consts τ₇ := hf7.consts (by norm_num) (by simpa using h1)
          have hF7 : Frame 104 σ τ₇ := Frame.trans_mono (by simpa using h2) hf7 (by norm_num)
          unfold Frame at hf7
          apply WP.ite
          · intro hcnd
            apply WP.copy
            have : σ 104 < ((lo + hi) / 2) ^ σ 105 := by
              simpa [Cond.eval, hf7, hp, h3, h4, h5, h6] using hcnd
            have hs : rootStep (σ 104) (σ 105) (lo, hi) = (lo, (lo + hi) / 2) := by
              simp [rootStep, hlt', not_le.mpr this]
            rw [hs]
            refine ⟨⟨by simpa using hc7, by simpa using hF7, ?_⟩, ?_⟩ <;>
              simp [hf7, h3, h4, h5, h6, hz, ho]
            omega
          · intro hcnd
            apply WP.copy
            have : ((lo + hi) / 2) ^ σ 105 ≤ σ 104 := by
              simpa [Cond.eval, hf7, hp, h3, h4, h5, h6] using hcnd
            have hs : rootStep (σ 104) (σ 105) (lo, hi) = ((lo + hi) / 2, hi) := by
              simp [rootStep, hlt', this]
            rw [hs]
            refine ⟨⟨by simpa using hc7, by simpa using hF7, ?_⟩, ?_⟩ <;>
              simp [hf7, h3, h4, h5, h6, hz, ho]
            omega
        · simp [h5, h6]
          calc (lo + hi) / 2 ≤ σ 104 := by omega
            _ < 2 ^ K := hn
        · simpa [h4] using hb
      · intro hcnd
        apply WP.skip
        have : ¬ lo + 1 < hi := by simpa [Cond.eval, h5, h6] using hcnd
        have hs : rootStep (σ 104) (σ 105) (lo, hi) = (lo, hi) := by
          simp only [rootStep, this, ↓reduceIte]
        rw [hs]
        refine ⟨⟨by simpa using h1, by simpa using h2, ?_⟩, ?_⟩ <;>
          simp [h3, h4, h5, h6, hz, ho, h7, h8]
    · refine ⟨by simpa using hc, by simp, ?_⟩
      simp
    · simp [hc.1]
    · simp [hc.2]
    · exact hf
    · rintro σ' ⟨_, hF, -, -, h5, -⟩ - -
      refine ⟨?_, hF⟩
      rw [h5, rootSearch_eq_iterate]
      simp
  · ring_nf
    omega
end Cslib.Complexity.BinReg
