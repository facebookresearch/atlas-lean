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
# Bit length

`sizeProg` computes `Nat.size` of register `120` by repeated halving.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

open Function

/-- **Bit length.** Register `121` becomes `Nat.size` of register `120`, by halving register `120`
until it is `0` and counting the halvings; registers `120` to `127` may be clobbered. -/
def sizeProg : Stmt 128 :=
  .seq (.zero 121) (.loop (.lt 0 120) (.seq (.inc 121) (.half 120)))

private theorem size_eq_size_half_succ {x : ℕ} (h : 0 < x) : Nat.size x = Nat.size (x / 2) + 1 := by
  have h1 := size_div_two_lt h
  have h2 : x < 2 ^ (Nat.size (x / 2) + 1) := by
    have := Nat.lt_size_self (x / 2)
    rw [pow_succ]
    omega
  have := Nat.size_le.mpr h2
  omega

/-- **Specification of `sizeProg`.** With register `120` below `2 ^ K`, register `121` ends holding
`Nat.size` of register `120` within `4 * K + 8` steps; registers below `120` are unchanged. -/
theorem size_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hx : σ 120 < 2 ^ K) :
    WP sizeProg σ (4 * K + 8) fun σ' => σ' 121 = Nat.size (σ 120) ∧ Frame 120 σ σ' := by
  wp_apply WP.le
  · wp_apply WP.seq (WP.zero' 121)
    rintro σ₁ rfl
    wp_apply WP.loop' (fun τ => Consts τ ∧ Frame 120 σ τ ∧
        τ 121 + Nat.size (τ 120) = Nat.size (σ 120)) (fun τ => Nat.size (τ 120)) K
    · rintro τ ⟨hcτ, hfτ, hinv⟩ hcond
      have hpos : 0 < τ 120 := by simpa [Cond.eval, hcτ.1] using hcond
      wp_apply WP.seq (WP.inc' 121)
      rintro τ₁ rfl
      apply WP.half
      refine ⟨⟨(hcτ.upd 121 _).upd 120 _, (hfτ.upd 121 _).upd 120 _, ?_⟩, ?_⟩
      · simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
        rw [size_eq_size_half_succ hpos] at hinv
        omega
      · simp only [update_self]
        exact size_div_two_lt hpos
    · exact ⟨hc.upd 121 _, (Frame.refl _ _).upd 121 _, by simp⟩
    · simpa using size_le_of_lt hx
    · rintro σ' ⟨_, hf, hinv⟩ hcond
      refine ⟨?_, hf⟩
      have : σ' 120 = 0 := by simpa [Cond.eval, hf 0 (by simp), hc.1] using hcond
      simpa [this] using hinv
  · omega

end Cslib.Complexity.BinReg
