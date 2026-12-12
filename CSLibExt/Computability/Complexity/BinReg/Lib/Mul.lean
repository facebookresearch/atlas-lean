/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Lib.Basic

/-!
# Multiplication by shift and add

`mulProg` multiplies register `120` by register `121` into register `122`, in a number of steps
linear in the bit length of register `121`.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

open Function

/-- **Multiplication.** Register `122` becomes the product of registers `120` and `121`, by
shift and add over the bits of register `121`; registers `120` and `121` are clobbered. -/
def mulProg : Stmt 128 :=
  .seq (.zero 122) (.loop (.lt 0 121)
    (.seq (.ite (.odd 121) (.add 122 122 120) skip) (.seq (.dbl 120) (.half 121))))


/-- **Specification of `mulProg`.** With register `121` below `2 ^ Bn`, register `122` ends
holding the product of registers `120` and `121` within `6 * Bn + 7` steps; registers below `120`
are unchanged. -/
theorem mul_spec {Bn : ℕ} {σ : Rg} (hc : Consts σ) (hb : σ 121 < 2 ^ Bn) :
    WP mulProg σ (6 * Bn + 7) fun σ' => σ' 122 = σ 120 * σ 121 ∧ Frame 120 σ σ' := by
  wp_apply WP.le
  · wp_apply WP.seq (WP.zero' 122)
    rintro σ₁ rfl
    wp_apply WP.loop' (fun τ => Consts τ ∧ Frame 120 σ τ ∧
        τ 122 + τ 120 * τ 121 = σ 120 * σ 121) (fun τ => Nat.size (τ 121)) Bn
    · rintro τ ⟨hcτ, hfτ, hinv⟩ hcond
      have hpos : 0 < τ 121 := by simpa [Cond.eval, hcτ.1] using hcond
      wp_apply WP.seq (P := fun τ' => Consts τ' ∧ Frame 120 σ τ' ∧ τ' 121 = τ 121 ∧
          τ' 120 = τ 120 ∧ τ' 122 + 2 * τ' 120 * (τ' 121 / 2) = σ 120 * σ 121)
      · wp_apply WP.ite
        · intro h
          apply WP.add
          have hodd : τ 121 % 2 = 1 := by simpa [Cond.eval] using h
          refine ⟨hcτ.upd 122 _, hfτ.upd 122 _, by simp, by simp, ?_⟩
          simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
          rw [← hinv]
          have := Nat.div_add_mod (τ 121) 2
          rw [hodd] at this
          nlinarith
        · intro h
          apply WP.skip
          have hev : τ 121 % 2 = 0 := by
            have : ¬ τ 121 % 2 = 1 := by simpa [Cond.eval] using h
            omega
          refine ⟨hcτ, hfτ, rfl, rfl, ?_⟩
          rw [← hinv]
          have := Nat.div_add_mod (τ 121) 2
          rw [hev] at this
          nlinarith
      · rintro τ₁ ⟨hc₁, hf₁, h1, h2, h3⟩
        wp_apply WP.seq (WP.dbl' 120)
        rintro τ₂ rfl
        apply WP.half
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · exact (hc₁.upd 120 _).upd 121 _
        · exact (hf₁.upd 120 _).upd 121 _
        · simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
          rw [← h3]
        · simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne, h1]
          exact size_div_two_lt hpos
    · exact ⟨hc.upd 122 _, (Frame.refl _ _).upd 122 _, by simp⟩
    · simpa using size_le_of_lt hb
    · rintro σ' ⟨_, hf, hinv⟩ hcond
      refine ⟨?_, hf⟩
      have : σ' 121 = 0 := by simpa [Cond.eval, hf 0 (by simp), hc.1] using hcond
      simpa [this] using hinv
  · omega
end Cslib.Complexity.BinReg
