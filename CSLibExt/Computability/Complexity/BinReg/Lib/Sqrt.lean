/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Lib.Mul
public import CSLibExt.Computability.Complexity.BinReg.Lib.Test

/-!
# Integer square roots

`sqrtProg` computes `Nat.sqrt` of register `112` by counting up.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

open Function

/-- **Integer square root.** Register `113` becomes `Nat.sqrt` of register `112`, by counting
register `113` up from `0` while the square of its successor is at most register `112`, for one
more round than register `112`; registers `112` to `127` may be clobbered. -/
def sqrtProg : Stmt 128 :=
  .seq (.zero 113) (.seq (.copy 114 112) (.seq (.inc 114) (forLoop 0 1 114
    (.seq (.copy 120 113) (.seq (.inc 120) (.seq (.copy 121 120)
      (.seq mulProg (.seq (leT 123 122 112) (.add 113 113 123)))))))))

private theorem iterate_sqrt_step (v n : ℕ) :
    (fun s => s + if (s + 1) * (s + 1) ≤ v then 1 else 0)^[n] 0 = min n (Nat.sqrt v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    simp only [← Nat.le_sqrt]
    split_ifs <;> omega

/-- **Specification of `sqrtProg`.** With register `112` below `K`, register `113` ends holding
`Nat.sqrt` of register `112` within `(K + 2) * (6 * K + 24)` steps; registers below `112` are
unchanged. -/
theorem sqrt_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hv : σ 112 + 1 ≤ K) :
    WP sqrtProg σ ((K + 2) * (6 * K + 24)) fun σ' =>
      σ' 113 = Nat.sqrt (σ 112) ∧ Frame 112 σ σ' := by
  wp_apply WP.le
  · wp_apply WP.seq (WP.zero' 113)
    rintro σ₁ rfl
    wp_apply WP.seq (WP.copy' 114 112)
    rintro σ₂ rfl
    wp_apply WP.seq (WP.inc' 114)
    rintro σ₃ rfl
    refine (WP.forLoop (k := 114) (by decide) (by decide)
      (fun s τ => Consts τ ∧ Frame 112 σ τ ∧ τ 112 = σ 112 ∧ τ 113 = s ∧ s ≤ Nat.sqrt (σ 112))
      (fun s => s + if (s + 1) * (s + 1) ≤ σ 112 then 1 else 0)
      (1 + (1 + (1 + (6 * K + 7 + (4 + 1))))) (σ 112 + 1) (a := 0) ?_ ?_ ?_ (by simp)
      (by simp [hc.1]) (by simp [hc.2])).post ?_
    · rintro a τ v ⟨hcτ, hfτ, h2, h3, ha⟩
      exact ⟨hcτ.upd 114 _, hfτ.upd 114 _, by simp [h2], by simp [h3], ha⟩
    · rintro s τ ⟨hcτ, hfτ, h2, h3, hs⟩ hz ho hpos
      wp_apply WP.seq (WP.copy' 120 113)
      rintro τ₁ rfl
      wp_apply WP.seq (WP.inc' 120)
      rintro τ₂ rfl
      wp_apply WP.seq (WP.copy' 121 120)
      rintro τ₃ hτ₃
      have hc₃ : Consts τ₃ := hτ₃ ▸ ((hcτ.upd 120 _).upd 120 _).upd 121 _
      have hb : τ₃ 121 < 2 ^ K := by
        have := Nat.sqrt_le_self (σ 112)
        have := Nat.lt_two_pow_self (n := K)
        simp [hτ₃, h3]
        omega
      wp_apply WP.seq (mul_spec hc₃ hb)
      rintro τ₄ ⟨hm, hf₄⟩
      have hf : Frame 112 σ τ₄ :=
        (hτ₃ ▸ ((hfτ.upd 120 _).upd 120 _).upd 121 _).trans (hf₄.mono (by omega))
      have hc₄ : Consts τ₄ := hf₄.consts (by omega) hc₃
      wp_apply WP.seq (leT_spec 123 122 112 τ₄)
      rintro τ₅ rfl
      apply WP.add
      have h112 : τ₄ 112 = σ 112 := by simp [hf₄ 112 (by decide), hτ₃, h2]
      have h113 : τ₄ 113 = s := by simp [hf₄ 113 (by decide), hτ₃, h3]
      have h122 : τ₄ 122 = (s + 1) * (s + 1) := by simp [hm, hτ₃, h3]
      refine ⟨⟨(hc₄.upd 123 _).upd 113 _, (hf.upd 123 _).upd 113 _, by simp [h112], ?_, ?_⟩,
        ?_, ?_, ?_⟩
      · simp [h112, h113, h122]
      · have := (Nat.le_sqrt (m := s + 1) (n := σ 112))
        split_ifs <;> omega
      · simp [hf₄ 114 (by decide), hτ₃]
      · simp [hf₄ 0 (by decide), hτ₃, hz]
      · simp [hf₄ 1 (by decide), hτ₃, ho]
    · exact ⟨((hc.upd 113 _).upd 114 _).upd 114 _,
        (((Frame.refl _ _).upd 113 _).upd 114 _).upd 114 _, by simp, by simp, by simp⟩
    · rintro σ' ⟨⟨_, hf, -, h, -⟩, -⟩
      refine ⟨?_, hf⟩
      rw [h, iterate_sqrt_step]
      have := Nat.sqrt_le_self (σ 112)
      omega
  · nlinarith

end Cslib.Complexity.BinReg
