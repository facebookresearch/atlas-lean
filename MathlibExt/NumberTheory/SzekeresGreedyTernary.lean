/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum

/-!
# Characterize the greedy nonaveraging sequence by its ternary digits

## References

* L. Moser, [*An Introduction to the Theory of Numbers*](http://www.trillia.com/moser-number.html), The Trillia Group, 2011, Chapter 7, p. 61, paragraph on Szekeres’ greedy nonaveraging sequence.
-/

namespace Nat

/-- **Digits of Szekeres' sequence.** A nonnegative integer is accepted if every ternary
digit is zero or one. Moser's positive sequence is obtained by adding one.

Source: L. Moser, [*An Introduction to the Theory of Numbers*](http://www.trillia.com/moser-number.html), The Trillia Group, 2011, Chapter 7, p. 61, paragraph on Szekeres’ greedy nonaveraging sequence. -/
@[expose] public def TernaryZeroOne (n : ℕ) : Prop := ∀ j : ℕ, n / 3 ^ j % 3 < 2

private lemma digit_step (n : ℕ) : TernaryZeroOne n ↔ n % 3 < 2 ∧ TernaryZeroOne (n/3) := by
  have h (j : ℕ) : (n/3) / 3^j = n / 3^(j+1) := by rw [Nat.div_div_eq_div_mul, pow_succ']
  constructor
  · intro H; exact ⟨by simpa using H 0, fun j ↦ h j ▸ H (j+1)⟩
  · rintro ⟨ht,H⟩ ( _ | j )
    · simpa using ht
    · rw [← h]; exact H j

private lemma no_progression (s : ℕ) : ∀ a b c : ℕ, a+b+c = s → TernaryZeroOne a →
    TernaryZeroOne b → TernaryZeroOne c → a+c=2*b → a=b := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b c hs ha hb hc he
    obtain ⟨a₀,ha⟩ := (digit_step _).mp ha
    obtain ⟨b₀,hb⟩ := (digit_step _).mp hb
    obtain ⟨c₀,hc⟩ := (digit_step _).mp hc
    by_cases hz : s = 0
    · omega
    have h₁ : a/3+c/3=2*(b/3) := by omega
    have h₂ := ih (a/3+b/3+c/3) (by omega) _ _ _ rfl ha hb hc h₁
    omega

private lemma cover (n : ℕ) : ∃ a b : ℕ, TernaryZeroOne a ∧ TernaryZeroOne b ∧
    a ≤ b ∧ b ≤ n ∧ a+n=2*b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · subst n; exact ⟨0,0,by intro j; simp,by intro j; simp,by decide,by decide,rfl⟩
    obtain ⟨a,b,ha,hb,hab,hb',he⟩ := ih (n/3) (by omega)
    have lift (x r : ℕ) (h : TernaryZeroOne x) (hr : r < 2) : TernaryZeroOne (3*x+r) := by
      apply (digit_step _).mpr
      exact ⟨by omega, by rwa [show (3*x+r)/3=x by omega]⟩
    rcases (by omega : n%3=0 ∨ n%3=1 ∨ n%3=2) with H | H | H
    · exact ⟨3*a+0,3*b+0,lift _ 0 ha (by decide),lift _ 0 hb (by decide),by omega,by omega,by omega⟩
    · exact ⟨3*a+1,3*b+1,lift _ 1 ha (by decide),lift _ 1 hb (by decide),by omega,by omega,by omega⟩
    · exact ⟨3*a+0,3*b+1,lift _ 0 ha (by decide),lift _ 1 hb (by decide),by omega,by omega,by omega⟩

/-- **Szekeres' greedy nonaveraging sequence.** The ternary zero-one set contains $n$ if
and only if adjoining $n$ to its earlier entries creates no nonconstant three-term progression.
Thus the greedy construction starting at zero accepts exactly the stated digit strings.

Source: L. Moser, [*An Introduction to the Theory of Numbers*](http://www.trillia.com/moser-number.html), The Trillia Group, 2011, Chapter 7, p. 61, paragraph on Szekeres’ greedy nonaveraging sequence. -/
public theorem szekeres_greedy_iff (n : ℕ) : TernaryZeroOne n ↔
    ¬∃ a b : ℕ, a < b ∧ b < n ∧ TernaryZeroOne a ∧ TernaryZeroOne b ∧ a+n=2*b := by
  constructor
  · rintro hn ⟨a,b,h₁,h₂,ha,hb,he⟩
    exact h₁.ne (no_progression _ a b n rfl ha hb hn he)
  · intro hfree; by_contra hn; apply hfree
    obtain ⟨a,b,ha,hb,h₁,h₂,he⟩ := cover n
    have h : b ≠ n := fun e ↦ hn (e ▸ hb)
    exact ⟨a,b,by omega,by omega,ha,hb,he⟩

end Nat
