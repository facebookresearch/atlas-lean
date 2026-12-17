/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.AntimirovPartialDerivatives

@[expose] public section

namespace RegularExpression

variable {α : Type*}

private def mirror : RegularExpression α → RegularExpression α
  | .zero => 0
  | .epsilon => 1
  | .char a => .char a
  | .plus p q => mirror p + mirror q
  | .comp p q => mirror q * mirror p
  | .star p => (mirror p).star

private theorem matches_mirror (p : RegularExpression α) :
    (mirror p).matches' = p.matches'.reverse := by
  induction p with
  | zero => rfl
  | epsilon => exact Language.reverse_one.symm
  | char a =>
    ext w
    change (w = [a]) ↔ w.reverse = [a]
    constructor
    · rintro rfl; rfl
    · intro h
      simpa using congrArg List.reverse h
  | plus p q hp hq => simp only [mirror, matches', hp, hq, Language.reverse_add]
  | comp p q hp hq => simp only [mirror, matches', hp, hq, Language.reverse_mul]
  | star p hp => simp only [mirror, matches', hp, Language.reverse_kstar]

private theorem nullable_mirror (p : RegularExpression α) :
    (mirror p).matchEpsilon = p.matchEpsilon := by
  induction p <;> simp [mirror, matchEpsilon, *, Bool.and_comm]

/-- **Restriction of a regular expression by its last letter.** For a letter $a$ the right
derivative $D_a(r)$ restricts the expression $r$ to prefixes of words ending in $a$. In a
concatenation $pq$ the last letter comes from $q$, or from $p$ if $q$ can be empty. For a
Kleene star the last letter comes from the final nonempty factor.

Source: B. Barak, [*Introduction to Theoretical Computer
Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf), version of 6 December 2023,
Algorithm 6.13, p. 235. -/
def rightDeriv [DecidableEq α] : RegularExpression α → α → RegularExpression α
  | .zero, _ | .epsilon, _ => 0
  | .char b, a => if b = a then 1 else 0
  | .plus p q, a => rightDeriv p a + rightDeriv q a
  | .comp p q, a =>
    if q.matchEpsilon then p * rightDeriv q a + rightDeriv p a else p * rightDeriv q a
  | .star p, a => p.star * rightDeriv p a

private theorem mirror_rightDeriv [DecidableEq α] (p : RegularExpression α) (a : α) :
    mirror (p.rightDeriv a) = (mirror p).deriv a := by
  induction p with
  | zero | epsilon => rfl
  | char b => by_cases h : b = a <;> simp [mirror, rightDeriv, h]
  | plus p q hp hq => exact congrArg₂ (· + ·) hp hq
  | comp p q hp hq =>
    cases h : q.matchEpsilon <;> simp [deriv, rightDeriv, mirror, nullable_mirror, h, hp, hq]
  | star p hp => change mirror (p.rightDeriv a) * (mirror p).star = _; rw [hp]; rfl

/-- **Correctness of a last-letter restriction.** A word $w$ matches the right derivative of
$r$ by $a$ exactly when $wa$ matches $r$.

Source: B. Barak, [*Introduction to Theoretical Computer
Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf), version of 6 December 2023,
Algorithm 6.13, p. 235, and its semantics. -/
theorem mem_matches'_rightDeriv [DecidableEq α] (p : RegularExpression α) (a : α) (w : List α) :
    w ∈ (p.rightDeriv a).matches' ↔ w ++ [a] ∈ p.matches' := by
  rw [← Language.reverse_mem_reverse, ← matches_mirror, mirror_rightDeriv, matches'_deriv,
    Language.mem_leftQuotient, matches_mirror, Language.mem_reverse]
  simp

/-- **Matching a regular expression from the right.** Restrict the expression by each letter of
the word in right-to-left order and test whether the resulting expression matches the empty word.

Source: B. Barak, [*Introduction to Theoretical Computer
Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf), version of 6 December 2023,
Algorithm 6.14, p. 235. -/
def matchFromRight [DecidableEq α] (p : RegularExpression α) (w : List α) : Bool :=
  (w.foldr (fun a q => q.rightDeriv a) p).matchEpsilon

/-- **Correctness of right-derivative matching.** The right-to-left matcher accepts a word if
and only if it belongs to the language of its regular expression.

Source: B. Barak, [*Introduction to Theoretical Computer
Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf), version of 6 December 2023,
Algorithm 6.14 and its correctness argument, pp. 235–236. -/
theorem matchFromRight_iff [DecidableEq α] (p : RegularExpression α) (w : List α) :
    p.matchFromRight w = true ↔ w ∈ p.matches' := by
  induction w using List.reverseRecOn generalizing p with
  | nil => exact matchEpsilon_iff p
  | append_singleton w a ih =>
    change (List.foldr _ p (w ++ [a])).matchEpsilon = true ↔ _
    rw [List.foldr_append]
    exact (ih (p.rightDeriv a)).trans (mem_matches'_rightDeriv p a w)

end RegularExpression
