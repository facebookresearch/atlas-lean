/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Lib.DivMod
public import CSLibExt.Computability.Complexity.BinReg.Lib.Mul
public import CSLibExt.Computability.Complexity.BinReg.Lib.Test
public import CSLibExt.Computability.Complexity.BinReg.AKSProgram.Model

/-!
# The search for the AKS modulus

`goodProg` runs the order loop `orderLoop` of the AKS-modulus test `goodRef`, and `findRProg`
runs the modulus search `findR`.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

open Function Cslib.Algorithms.Lean.AKS.Ref Cslib.Complexity.BinReg.AKSModel

/-- **The AKS-modulus test.** Register `108` becomes `1` if `orderLoop n r k 1` holds and `0`
otherwise, for `n, r, k` in registers `104, 105, 106`; registers `104` to `127` may be
clobbered. -/
def goodProg : Stmt 128 :=
  .seq (.zero 107) (.seq (.inc 107) (.seq (.zero 108) (.seq (.inc 108) (forLoop 0 1 106
    (.ite (.lt 0 108)
      (.seq (.copy 120 107) (.seq (.copy 121 104) (.seq mulProg (.seq (.copy 120 122)
        (.seq (.copy 121 105) (.seq divModProg (.seq (.copy 107 123) (.seq (eqT 109 107 1)
          (.ite (.lt 0 109) (.zero 108) skip)))))))))
      skip)))))

/-- **Specification of `goodProg`.** -/
theorem good_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hr : 2 ≤ σ 105)
    (hrn : σ 105 * σ 104 < 2 ^ K) (hk : σ 106 ≤ K) :
    WP goodProg σ (100 * (K + 1) ^ 2) fun σ' =>
      σ' 108 = (orderLoop (σ 104) (σ 105) (σ 106) 1).toNat ∧ Frame 104 σ σ' := by
  have hnK : σ 104 < 2 ^ K := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hrn
  wp_apply WP.le
  · wp_apply WP.seq (WP.zero' 107)
    rintro σ₁ rfl
    wp_apply WP.seq (WP.inc' 107)
    rintro σ₂ rfl
    wp_apply WP.seq (WP.zero' 108)
    rintro σ₃ rfl
    wp_apply WP.seq (WP.inc' 108)
    rintro σ₄ rfl
    norm_regs
    wp_apply WP.forLoop' (by decide) (by decide)
      (fun (p : Bool × ℕ) τ => Consts τ ∧ Frame 104 σ τ ∧ τ 104 = σ 104 ∧ τ 105 = σ 105 ∧
        τ 107 = p.2 ∧ τ 108 = p.1.toNat ∧ p.2 < σ 105)
      (orderStep (σ 104) (σ 105)) _ K (a := (true, 1))
    · rintro p τ v ⟨h1, h2, h3, h4, h5, h6, h7⟩
      simp_all
    · intro i _ τ
      generalize (orderStep (σ 104) (σ 105))^[i] (true, 1) = p
      obtain ⟨fl, x⟩ := p
      rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ hz ho hpos
      dsimp only at h5 h6 h7
      wp_apply WP.ite
      · intro hfl
        have hfl' : fl = true := by
          cases fl
          · simp [Cond.eval, h6, hz] at hfl
          · rfl
        subst hfl'
        wp_apply WP.seq (WP.copy' 120 107)
        rintro τ₁ rfl
        wp_apply WP.seq (WP.copy' 121 104)
        rintro τ₂ rfl
        norm_regs
        wp_apply WP.seq (mul_spec (Bn := K) (by simpa using h1) (by simpa [h3] using hnK))
        rintro τ₃ ⟨hm3, hf3⟩
        norm_regs at hm3
        have hc3 : Consts τ₃ := hf3.consts (by norm_num) (by simpa using h1)
        have hF3 : Frame 104 σ τ₃ := Frame.trans_mono (by simpa using h2) hf3 (by norm_num)
        unfold Frame at hf3
        wp_apply WP.seq (WP.copy' 120 122)
        rintro τ₄ rfl
        wp_apply WP.seq (WP.copy' 121 105)
        rintro τ₅ rfl
        norm_regs
        wp_apply WP.seq (divMod_spec (K := K) (by simpa using hc3) ?_ ?_)
        · rintro τ₆ ⟨-, hd6, hf6⟩
          norm_regs at hd6
          have hc6 : Consts τ₆ := hf6.consts (by norm_num) (by simpa using hc3)
          have hF6 : Frame 104 σ τ₆ :=
            Frame.trans_mono ((hF3.upd 120 _).upd 121 _) hf6 (by norm_num)
          unfold Frame at hf6
          have e : τ₆ 123 = x * σ 104 % σ 105 := by
            rw [hd6]
            simp [hm3, hf3, h3, h4, h5]
          wp_apply WP.seq (WP.copy' 107 123)
          rintro τ₇ rfl
          wp_apply WP.seq (eqT_spec 109 107 1 _)
          rintro τ₈ rfl
          norm_regs
          have hmod : x * σ 104 % σ 105 < σ 105 := Nat.mod_lt _ (by omega)
          wp_apply WP.ite
          · intro hq
            apply WP.zero
            have hx1 : x * σ 104 % σ 105 = 1 := by
              by_contra hne
              simp [Cond.eval, e, hc6.1, hc6.2, hne] at hq
            simp only [orderStep, ↓reduceIte, hx1]
            refine ⟨⟨by simpa using hc6, by simpa using hF6, ?_⟩, ?_⟩ <;>
              simp [hf6, hf3, h3, h4, e, hx1, hz, ho]
            omega
          · intro hq
            apply WP.skip
            have hx1 : x * σ 104 % σ 105 ≠ 1 := by
              intro hne
              simp [Cond.eval, e, hc6.1, hc6.2, hne] at hq
            simp only [orderStep, ↓reduceIte, hx1]
            refine ⟨⟨by simpa using hc6, by simpa using hF6, ?_⟩, ?_⟩ <;>
              simp [hf6, hf3, h3, h4, h5, h6, e, hz, ho, hmod]
        · simp [hf3, h4]
          omega
        · have : x * σ 104 < 2 ^ K := lt_of_le_of_lt (Nat.mul_le_mul_right _ h7.le) hrn
          simpa [hm3, hf3, h3, h5] using this
      · intro hfl
        apply WP.skip
        have hfl' : fl = false := by
          cases fl
          · rfl
          · simp [Cond.eval, h6, hz] at hfl
        subst hfl'
        simp only [orderStep, Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, trivial, hz, ho⟩
    · refine ⟨by simpa using hc, by simp, by simp, by simp, by simp, by simp, by simp; omega⟩
    · simp [hc.1]
    · simp [hc.2]
    · simpa using hk
    · rintro σ' ⟨_, hF, -, -, -, h6, -⟩ - -
      refine ⟨?_, hF⟩
      rw [h6, orderLoop_eq_iterate]
      simp
  · ring_nf
    omega

/-- **The modulus search.** Register `99` becomes `findR n fuel 2` for `n` and `fuel` in
registers `96` and `98`, where register `97` holds `Nat.size n ^ 2`; registers `96` to `127` may
be clobbered. -/
def findRProg : Stmt 128 :=
  .seq (.zero 99) (.seq (.inc 99) (.seq (.inc 99) (.seq (.zero 100) (forLoop 0 1 98
    (.ite (.lt 0 100) skip
      (.seq (.copy 104 96) (.seq (.copy 105 99) (.seq (.copy 106 97) (.seq goodProg
        (.ite (.lt 0 108) (.inc 100) (.inc 99)))))))))))

/-- **Specification of `findRProg`.** -/
theorem findR_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hS : σ 97 = Nat.size (σ 96) ^ 2)
    (hSK : σ 97 ≤ K) (hf : σ 98 ≤ K) (hrn : (σ 98 + 2) * σ 96 < 2 ^ K) :
    WP findRProg σ (200 * (K + 1) ^ 3) fun σ' =>
      σ' 99 = findR (σ 96) (σ 98) 2 ∧ Frame 96 σ σ' := by
  wp_apply WP.le
  · wp_apply WP.seq (WP.zero' 99)
    rintro σ₁ rfl
    wp_apply WP.seq (WP.inc' 99)
    rintro σ₂ rfl
    wp_apply WP.seq (WP.inc' 99)
    rintro σ₃ rfl
    wp_apply WP.seq (WP.zero' 100)
    rintro σ₄ rfl
    norm_regs
    wp_apply WP.forLoop' (by decide) (by decide)
      (fun (p : Bool × ℕ) τ => Consts τ ∧ Frame 96 σ τ ∧ τ 96 = σ 96 ∧ τ 97 = σ 97 ∧
        τ 99 = p.2 ∧ τ 100 = p.1.toNat ∧ 2 ≤ p.2)
      (findStep (σ 96)) _ K (a := (false, 2))
    · rintro p τ v ⟨h1, h2, h3, h4, h5, h6, h7⟩
      simp_all
    · intro i hi τ
      have hle := findStep_iterate_le (σ 96) i (false, 2)
      generalize (findStep (σ 96))^[i] (false, 2) = p at hle
      obtain ⟨dn, r⟩ := p
      rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ hz ho hpos
      norm_regs at hi
      dsimp only at h5 h6 h7 hle
      wp_apply WP.ite
      · intro hd
        apply WP.skip
        have hd' : dn = true := by
          cases dn
          · simp [Cond.eval, h6, hz] at hd
          · rfl
        subst hd'
        simp only [findStep, ↓reduceIte]
        exact ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, trivial, hz, ho⟩
      · intro hd
        have hd' : dn = false := by
          cases dn
          · rfl
          · simp [Cond.eval, h6, hz] at hd
        subst hd'
        wp_apply WP.seq (WP.copy' 104 96)
        rintro τ₁ rfl
        wp_apply WP.seq (WP.copy' 105 99)
        rintro τ₂ rfl
        wp_apply WP.seq (WP.copy' 106 97)
        rintro τ₃ rfl
        norm_regs
        wp_apply WP.seq (good_spec (K := K) (by simpa using h1) ?_ ?_ ?_)
        · rintro τ₄ ⟨hg4, hf4⟩
          norm_regs at hg4
          have hc4 : Consts τ₄ := hf4.consts (by norm_num) (by simpa using h1)
          have hF4 : Frame 96 σ τ₄ := Frame.trans_mono (by simpa using h2) hf4 (by norm_num)
          unfold Frame at hf4
          have hgood : τ₄ 108 = (goodRef (σ 96) r).toNat := by
            rw [hg4, h3, h4, h5, goodRef, hS]
          wp_apply WP.ite
          · intro hq
            apply WP.inc
            have hg : goodRef (σ 96) r = true := by
              cases hgv : goodRef (σ 96) r
              · simp [Cond.eval, hgood, hc4.1, hgv] at hq
              · rfl
            simp only [findStep, Bool.false_eq_true, ↓reduceIte, hg]
            refine ⟨⟨by simpa using hc4, by simpa using hF4, ?_⟩, ?_⟩ <;>
              simp [hf4, h3, h4, h5, h6, h7, hz, ho]
          · intro hq
            apply WP.inc
            have hg : goodRef (σ 96) r = false := by
              cases hgv : goodRef (σ 96) r
              · rfl
              · simp [Cond.eval, hgood, hc4.1, hgv] at hq
            simp only [findStep, Bool.false_eq_true, ↓reduceIte, hg]
            refine ⟨⟨by simpa using hc4, by simpa using hF4, ?_⟩, ?_⟩ <;>
              simp [hf4, h3, h4, h5, h6, hz, ho]
            omega
        · simpa [h5] using h7
        · simp only [h5, h3]
          calc r * σ 96 ≤ (σ 98 + 2) * σ 96 := Nat.mul_le_mul_right _ (by omega)
            _ < 2 ^ K := hrn
        · simpa [h4] using hSK
    · refine ⟨by simpa using hc, by simp, by simp, by simp, by simp, by simp, by simp⟩
    · simp [hc.1]
    · simp [hc.2]
    · simpa using hf
    · rintro σ' ⟨_, hF, -, -, h5, -⟩ - -
      refine ⟨?_, hF⟩
      rw [h5, findR_eq_iterate]
      simp
  · ring_nf
    omega
end Cslib.Complexity.BinReg
