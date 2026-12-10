/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Lib.DivMod
public import CSLibExt.Computability.Complexity.BinReg.Lib.Mul
public import CSLibExt.Computability.Complexity.BinReg.AKSProgram.ModelPoly

/-!
# Packed polynomial normal forms and products

`normProg` computes the normal form `normalize` of a packed polynomial coefficient by
coefficient, and `pmmProg` multiplies two packed polynomials modulo `X ^ r - 1` and `n`
(`polyMulMod`).
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

open Function Cslib.Algorithms.Lean.AKS.Ref Cslib.Complexity.BinReg.AKSModel

/-- **Division with remainder on staged arguments.** Copy registers `a` and `b` to registers
`120` and `121` and run `divModProg`. -/
def divModCall (a b : Fin 128) : Stmt 128 := .seq (.copy 120 a) (.seq (.copy 121 b) divModProg)

/-- **Specification of `divModCall`.** With register `b` positive and register `a` below
`2 ^ K`, registers `122` and `123` end holding the quotient and the remainder of register `a`
divided by register `b` within `20 * K + 22` steps; registers below `120` are unchanged. -/
theorem divModCall_spec {K : ℕ} {τ : Rg} {a b : Fin 128} (hb : b ≠ 120) (hc : Consts τ)
    (hd : 0 < τ b) (hx : τ a < 2 ^ K) :
    WP (divModCall a b) τ (20 * K + 22) fun τ' =>
      τ' 122 = τ a / τ b ∧ τ' 123 = τ a % τ b ∧ Frame 120 τ τ' := by
  unfold divModCall
  wp_apply WP.le
  · wp_apply WP.seq (WP.copy' 120 a)
    rintro τ₁ rfl
    wp_apply WP.seq (WP.copy' 121 b)
    rintro τ₂ rfl
    have e120 : update (update τ 120 (τ a)) 121 (update τ 120 (τ a) b) 120 = τ a := by simp
    have e121 : update (update τ 120 (τ a)) 121 (update τ 120 (τ a) b) 121 = τ b := by
      simp [hb]
    refine (divMod_spec (K := K) (by simpa using hc) (by rw [e121]; exact hd)
      (by rw [e120]; exact hx)).post ?_
    rintro τ' ⟨h1, h2, hf⟩
    rw [e120, e121] at h1 h2
    exact ⟨h1, h2, Frame.trans_mono (by simp) hf le_rfl⟩
  · omega

/-- **Multiplication on staged arguments.** Copy registers `a` and `b` to registers `120` and
`121` and run `mulProg`. -/
def mulCall (a b : Fin 128) : Stmt 128 := .seq (.copy 120 a) (.seq (.copy 121 b) mulProg)

/-- **Specification of `mulCall`.** With register `b` below `2 ^ Bn`, register `122` ends
holding the product of registers `a` and `b` within `6 * Bn + 9` steps; registers below `120`
are unchanged. -/
theorem mulCall_spec {Bn : ℕ} {τ : Rg} {a b : Fin 128} (hb : b ≠ 120) (hc : Consts τ)
    (hx : τ b < 2 ^ Bn) :
    WP (mulCall a b) τ (6 * Bn + 9) fun τ' => τ' 122 = τ a * τ b ∧ Frame 120 τ τ' := by
  unfold mulCall
  wp_apply WP.le
  · wp_apply WP.seq (WP.copy' 120 a)
    rintro τ₁ rfl
    wp_apply WP.seq (WP.copy' 121 b)
    rintro τ₂ rfl
    have e120 : update (update τ 120 (τ a)) 121 (update τ 120 (τ a) b) 120 = τ a := by simp
    have e121 : update (update τ 120 (τ a)) 121 (update τ 120 (τ a) b) 121 = τ b := by
      simp [hb]
    refine (mul_spec (Bn := Bn) (by simpa using hc) (by rw [e121]; exact hx)).post ?_
    rintro τ' ⟨h1, hf⟩
    rw [e120, e121] at h1
    exact ⟨h1, Frame.trans_mono (by simp) hf le_rfl⟩
  · omega

/-- **Normal forms of packed polynomials.** Register `116` becomes `normalize n r pw s` for
`n, pw, r, s` in registers `112, 113, 114, 115`; registers `112` to `127` may be clobbered. -/
def normProg : Stmt 128 :=
  .seq (.zero 116) (.seq (.zero 117) (.seq (.inc 117) (forLoop 0 1 114
    (.seq (divModCall 115 113) (.seq (.copy 115 122) (.seq (divModCall 123 112)
      (.seq (mulCall 117 123) (.seq (.add 116 116 122) (.seq (mulCall 117 113)
        (.copy 117 122))))))))))

/-- **Specification of `normProg`.** -/
theorem norm_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : 0 < σ 112) (hn' : σ 112 < 2 ^ K)
    (hpw : 0 < σ 113) (hpw' : σ 113 < 2 ^ K) (hr : σ 114 ≤ K) (hs : σ 115 < 2 ^ K) :
    WP normProg σ (100 * (K + 1) ^ 2) fun σ' =>
      σ' 116 = normalize (σ 112) (σ 114) (σ 113) (σ 115) ∧ Frame 112 σ σ' := by
  wp_apply WP.le
  · wp_apply WP.seq (WP.zero' 116)
    rintro σ₁ rfl
    wp_apply WP.seq (WP.zero' 117)
    rintro σ₂ rfl
    wp_apply WP.seq (WP.inc' 117)
    rintro σ₃ rfl
    norm_regs
    wp_apply WP.forLoop' (by decide) (by decide)
      (fun (p : ℕ × ℕ × ℕ) τ => Consts τ ∧ Frame 112 σ τ ∧ τ 112 = σ 112 ∧ τ 113 = σ 113 ∧
        τ 115 = p.1 ∧ τ 116 = p.2.1 ∧ τ 117 = p.2.2 ∧ p.1 ≤ σ 115)
      (redStep (σ 112) (σ 113)) _ K (a := (σ 115, 0, 1))
    · rintro p τ v ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      simp_all
    · intro i _ τ
      generalize (redStep (σ 112) (σ 113))^[i] (σ 115, 0, 1) = p
      obtain ⟨s, acc, sh⟩ := p
      rintro ⟨h1, h2, h12, h13, h15, h16, h17, hsle⟩ hz ho hpos
      dsimp only at h15 h16 h17 hsle
      wp_apply WP.seq (divModCall_spec (K := K) (by decide) h1 (by rw [h13]; exact hpw)
        (by rw [h15]; omega))
      rintro τ₁ ⟨hq1, hr1, hf1⟩
      have hc1 := hf1.consts (by norm_num) h1
      have hF1 := Frame.trans_mono h2 hf1 (by norm_num)
      unfold Frame at hf1
      wp_apply WP.seq (WP.copy' 115 122)
      rintro τ₂ rfl
      wp_apply WP.seq (divModCall_spec (K := K) (by decide) (by simpa using hc1)
        (by simpa [hf1, h12] using hn)
        (by simpa [hr1, h13] using lt_of_lt_of_le (Nat.mod_lt _ hpw) hpw'.le))
      rintro τ₃ ⟨hq3, hr3, hf3⟩
      have hc3 := hf3.consts (by norm_num) (by simpa using hc1)
      have hF3 := Frame.trans_mono (hF1.upd 115 _) hf3 (by norm_num)
      unfold Frame at hf3
      norm_regs at hr3
      have hcoef : τ₃ 123 < σ 112 := by
        rw [hr3, hf1 112 (by decide), h12]
        exact Nat.mod_lt _ hn
      wp_apply WP.seq (mulCall_spec (Bn := K) (by decide) hc3 (by omega))
      rintro τ₄ ⟨hm4, hf4⟩
      have hc4 := hf4.consts (by norm_num) hc3
      have hF4 := Frame.trans_mono hF3 hf4 (by norm_num)
      unfold Frame at hf4
      wp_apply WP.seq (WP.add' 116 116 122)
      rintro τ₅ rfl
      wp_apply WP.seq (mulCall_spec (Bn := K) (by decide) (by simpa using hc4)
        (by simpa [hf4, hf3, hf1, h13] using hpw'))
      rintro τ₆ ⟨hm6, hf6⟩
      have hc6 := hf6.consts (by norm_num) (by simpa using hc4)
      have hF6 := Frame.trans_mono (hF4.upd 116 _) hf6 (by norm_num)
      unfold Frame at hf6
      apply WP.copy
      refine ⟨⟨by simpa using hc6, by simpa using hF6, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · simp [hf6, hf4, hf3, hf1, h12]
      · simp [hf6, hf4, hf3, hf1, h13]
      · simp [hf6, hf4, hf3, hq1, h15, h13, redStep]
      · simp [hf6, hf4, hm4, hf3, hr3, hr1, hf1, h16, h15, h17, h13, h12, redStep, mul_comm]
      · simp [hm6, hf4, hf3, hf1, h17, h13, redStep]
      · simp only [redStep]
        exact (Nat.div_le_self _ _).trans hsle
      · simp [hf6, hf4, hf3, hf1]
      · simp [hf6, hf4, hf3, hf1, hz]
      · simp [hf6, hf4, hf3, hf1, ho]
    · simpa using hc
    · simp [hc.1]
    · simp [hc.2]
    · simpa using hr
    · rintro σ' ⟨_, hF, -, -, -, h6, -⟩ - -
      refine ⟨?_, hF⟩
      rw [h6, Cslib.Algorithms.Lean.AKS.Ref.normalize, reduceCoeffs_eq_iterate]
      simp
  · nlinarith

/-- **Products of packed polynomials.** Register `110` becomes `polyMulMod n r pw a b` for
`n, r, pw, a, b` in registers `104, 105, 106, 108, 109`, where register `107` holds `pw ^ r`;
registers `104` to `127` may be clobbered. -/
def pmmProg : Stmt 128 :=
  .seq (mulCall 108 109) (.seq (.copy 111 122) (.seq (divModCall 111 107)
    (.seq (.add 111 122 123) (.seq (.copy 112 104) (.seq (.copy 113 106) (.seq (.copy 114 105)
      (.seq (.copy 115 111) (.seq normProg (.copy 110 116)))))))))

/-- **Specification of `pmmProg`.** -/
theorem pmm_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : 0 < σ 104) (hn' : σ 104 < 2 ^ K)
    (hr : σ 105 ≤ K) (hpw : 0 < σ 106) (hpw' : σ 106 < 2 ^ K) (hPR : σ 107 = σ 106 ^ σ 105)
    (hK : σ 107 * σ 107 < 2 ^ K) (ha : σ 108 < σ 107) (hb : σ 109 < σ 107) :
    WP pmmProg σ (200 * (K + 1) ^ 2) fun σ' =>
      σ' 110 = polyMulMod (σ 104) (σ 105) (σ 106) (σ 108) (σ 109) ∧ Frame 104 σ σ' := by
  have hP : 0 < σ 107 := hPR ▸ pow_pos hpw _
  have hab : σ 108 * σ 109 < σ 107 * σ 107 := Nat.mul_lt_mul'' ha hb
  wp_apply WP.le
  · wp_apply WP.seq (mulCall_spec (Bn := K) (by decide) hc (by nlinarith))
    rintro τ₁ ⟨hm1, hf1⟩
    have hc1 := hf1.consts (by norm_num) hc
    have hF1 : Frame 104 σ τ₁ := hf1.mono (by norm_num)
    unfold Frame at hf1
    wp_apply WP.seq (WP.copy' 111 122)
    rintro τ₂ rfl
    wp_apply WP.seq (divModCall_spec (K := K) (by decide) (by simpa using hc1)
      (by simpa [hf1] using hP) (by simp [hm1]; omega))
    rintro τ₃ ⟨hq3, hr3, hf3⟩
    have hc3 := hf3.consts (by norm_num) (by simpa using hc1)
    have hF3 := Frame.trans_mono (hF1.upd 111 _) hf3 (by norm_num)
    unfold Frame at hf3
    norm_regs at hq3
    norm_regs at hr3
    wp_apply WP.seq (WP.add' 111 122 123)
    rintro τ₄ rfl
    wp_apply WP.seq (WP.copy' 112 104)
    rintro τ₅ rfl
    wp_apply WP.seq (WP.copy' 113 106)
    rintro τ₆ rfl
    wp_apply WP.seq (WP.copy' 114 105)
    rintro τ₇ rfl
    wp_apply WP.seq (WP.copy' 115 111)
    rintro τ₈ rfl
    norm_regs
    have hs : σ 108 * σ 109 % σ 107 + σ 108 * σ 109 / σ 107 ≤ σ 108 * σ 109 := by
      have h1 := Nat.div_add_mod (σ 108 * σ 109) (σ 107)
      have h2 : σ 108 * σ 109 / σ 107 ≤ σ 107 * (σ 108 * σ 109 / σ 107) :=
        Nat.le_mul_of_pos_left _ hP
      omega
    have e104 : τ₃ 104 = σ 104 := by simp [hf3, hf1]
    have e105 : τ₃ 105 = σ 105 := by simp [hf3, hf1]
    have e106 : τ₃ 106 = σ 106 := by simp [hf3, hf1]
    have e107 : τ₃ 107 = σ 107 := by simp [hf3, hf1]
    have es : τ₃ 122 + τ₃ 123 = σ 108 * σ 109 % σ 107 + σ 108 * σ 109 / σ 107 := by
      rw [hq3, hr3, hf1 107 (by decide), hm1]
      omega
    wp_apply WP.seq (norm_spec (K := K) (by simpa using hc3) (by simpa [e104] using hn)
      (by simpa [e104] using hn') (by simpa [e106] using hpw) (by simpa [e106] using hpw')
      (by simpa [e105] using hr) (by simp [es]; omega))
    rintro τ₉ ⟨hn9, hf9⟩
    have hF9 := Frame.trans_mono (L := 104) (by simpa using hF3) hf9 (by norm_num)
    apply WP.copy
    refine ⟨?_, by simpa using hF9⟩
    simp only [update_self]
    rw [hn9]
    norm_regs
    rw [e104, e105, e106, es, polyMulMod, hPR]
  · nlinarith

end Cslib.Complexity.BinReg
