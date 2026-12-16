/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.ThueMorse
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
import Mathlib.Data.Nat.Count
import MathlibExt.Combinatorics.Words.ThueMorseRelativePosition

/-!
# Characterization of the Thue–Morse word among words starting with `abba`

Among binary words that start with `abba` and contain both letters infinitely often, the
Thue–Morse word is the only one whose relative position function factors through its letters
via an injective map.

## References

* Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
  Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Corollary 71
  (`jis-2025-25.1.5-cor-71`).
-/

namespace MetaMathlibExt

private theorem count_true_of_abba {w : ℕ → Bool} (h₀ : w 0 = true) (h₁ : w 1 = false)
    (h₂ : w 2 = false) : Nat.count (fun m => w m = true) 3 = 1 := by
  have f1 : ¬(w 1 = true) := by simp [h₁]
  have f2 : ¬(w 2 = true) := by simp [h₂]
  have e1 : Nat.count (fun m => w m = true) 3 = Nat.count (fun m => w m = true) 2 :=
    Nat.count_succ_eq_count (p := fun m => w m = true) (n := 2) f2
  have e2 : Nat.count (fun m => w m = true) 2 = Nat.count (fun m => w m = true) 1 :=
    Nat.count_succ_eq_count (p := fun m => w m = true) (n := 1) f1
  have e3 : Nat.count (fun m => w m = true) 1 = Nat.count (fun m => w m = true) 0 + 1 :=
    Nat.count_succ_eq_succ_count (p := fun m => w m = true) (n := 0) h₀
  rw [e1, e2, e3, Nat.count_zero, Nat.zero_add]

private theorem count_false_of_abba {w : ℕ → Bool} (h₀ : w 0 = true) (h₁ : w 1 = false) :
    Nat.count (fun m => w m = false) 2 = 1 := by
  have f0 : ¬(w 0 = false) := by simp [h₀]
  have e1 : Nat.count (fun m => w m = false) 2 = Nat.count (fun m => w m = false) 1 + 1 :=
    Nat.count_succ_eq_succ_count (p := fun m => w m = false) (n := 1) h₁
  have e2 : Nat.count (fun m => w m = false) 1 = Nat.count (fun m => w m = false) 0 :=
    Nat.count_succ_eq_count (p := fun m => w m = false) (n := 0) f0
  rw [e1, e2, Nat.count_zero, Nat.zero_add]

/-- **Characterization of the Thue–Morse word among words starting with $abba$.** Let
$w = \ell_0 \ell_1 \ell_2 \cdots$ be an infinite word over $\{a, b\}$ that begins with $abba$ and in
which both letters occur infinitely often, and let $r$ be its relative position function. Then
there is an injective map $\sigma \colon \{a, b\} \to \mathbb{Z}$ with $r(n) = \sigma(\ell_{n-1})$
for all $n \ge 1$ if and only if $w$ is the Thue–Morse word $t = abbabaab\cdots$ (the Thue–Morse
sequence with $0$ read as $a$ and $1$ as $b$).

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Corollary 71
(`jis-2025-25.1.5-cor-71`). -/
public theorem relativePosition_isomorphic_iff_thueMorse {w : ℕ → Bool}
    (hw : BothLettersInfinite w) (h₀ : w 0 = true) (h₁ : w 1 = false) (h₂ : w 2 = false)
    (h₃ : w 3 = true) :
    (∃ σ : Bool → ℤ, Function.Injective σ ∧ ∀ n, 1 ≤ n → relativePosition w n = σ (w (n - 1))) ↔
      w = (fun i => !thueMorse i) := by
  constructor
  · rintro ⟨σ, -, hσ⟩
    -- The `abba` prefix determines both values of `σ`, so injectivity is not needed here.
    have hr1 : relativePosition w 1 = 1 := relativePosition_one_of_head_ab h₀ h₁
    have hr2 : relativePosition w 2 = -1 := by
      have h := relativePosition_succ_eq_sub_of_count (k := 1) (i := 3) (j := 2) h₃ h₂
        (count_true_of_abba h₀ h₁ h₂) (count_false_of_abba h₀ h₁)
      have e1 : (1 : ℕ) + 1 = 2 := by omega
      have e2 : ((2 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) = -1 := by omega
      rw [e1, e2] at h
      exact h
    have hs1 : σ true = 1 := by
      have h := hσ 1 (by omega)
      rw [show (1 : ℕ) - 1 = 0 by omega, h₀, hr1] at h
      exact h.symm
    have hs2 : σ false = -1 := by
      have h := hσ 2 (by omega)
      rw [show (2 : ℕ) - 1 = 1 by omega, h₁, hr2] at h
      exact h.symm
    have hself : ∀ n, 1 ≤ n → relativePosition w n = if w (n - 1) then 1 else -1 := by
      intro n hn
      rw [hσ n hn]
      cases w (n - 1) <;> simp [hs1, hs2]
    exact (relativePosition_self_coding_iff_thueMorse hw h₀).mp hself
  · rintro rfl
    refine ⟨fun b => if b then (1 : ℤ) else -1, ?_, ?_⟩
    · intro a b hab
      cases a <;> cases b <;> simp_all
    · intro n hn
      have h := (relativePosition_self_coding_iff_thueMorse hw h₀).mpr rfl n hn
      exact h

end MetaMathlibExt
