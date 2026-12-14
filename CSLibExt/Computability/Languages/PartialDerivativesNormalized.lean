/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.AntimirovPartialDerivatives

/-!
# Partial derivatives are normalized Brzozowski derivatives

The function `pset` splits a regular expression into a finite set: it drops `0`, splits sums, and
splits the left factor of a concatenation. Applied to the Brzozowski derivative `r.deriv a`, it
gives the Antimirov partial derivatives `r.pder a`. The proof is by structural recursion on `r`:
the two definitions have the same shape, with `pset` turning each sum of `deriv` into a union and
each concatenation into the image under `(· * s)`.

Source: T. Nipkow and D. Traytel, "Unified decision procedures for regular expression
equivalence", Interactive Theorem Proving (ITP 2014), Lecture Notes in Computer Science 8558,
Springer, 2014, author copy <https://www21.in.tum.de/~nipkow/pubs/regex_equiv.pdf>,
Section 4.2.
-/

@[expose] public section

namespace RegularExpression

variable {α : Type*} [DecidableEq α]

/-- **Splitting a regular expression into a set.** For a regular expression over an alphabet
with decidable equality, `pset` is defined by structural recursion: `pset 0 = ∅`,
`pset 1 = {1}`, `pset b = {b}` for a letter `b`, `pset (r + s) = pset r ∪ pset s`,
`pset (r * s) = pset r ⊙ s` with `R ⊙ s = {t * s | t ∈ R}`, and `pset (r*) = {r*}`.

Source: T. Nipkow and D. Traytel, "Unified decision procedures for regular expression
equivalence", Interactive Theorem Proving (ITP 2014), Lecture Notes in Computer Science 8558,
Springer, 2014, author copy <https://www21.in.tum.de/~nipkow/pubs/regex_equiv.pdf>,
Section 4.2. -/
def pset : RegularExpression α → Finset (RegularExpression α)
  | 0 => ∅
  | 1 => {1}
  | char b => {char b}
  | r + s => pset r ∪ pset s
  | r * s => (pset r).image (· * s)
  | star r => {star r}

/-- **Partial derivatives are normalized Brzozowski derivatives.** For every regular expression
`r` over an alphabet with decidable equality and every letter `a`, splitting the Brzozowski
derivative `r.deriv a` into a set by `pset` gives the Antimirov partial derivatives:
`pset (r.deriv a) = r.pder a`.

Source: T. Nipkow and D. Traytel, "Unified decision procedures for regular expression
equivalence", Interactive Theorem Proving (ITP 2014), Lecture Notes in Computer Science 8558,
Springer, 2014, author copy <https://www21.in.tum.de/~nipkow/pubs/regex_equiv.pdf>,
Section 4.2. -/
theorem pset_deriv (r : RegularExpression α) (a : α) : pset (r.deriv a) = r.pder a := by
  induction r with
  | zero => rfl
  | epsilon => rfl
  | char b =>
    by_cases h : b = a
    · subst h
      simp [deriv, pset, pder]
    · simp [deriv, pset, pder, h]
  | plus r s ihr ihs =>
    change pset (r.deriv a + s.deriv a) = _
    simp only [pset, ihr, ihs, pder]
  | comp r s ihr ihs =>
    change pset (if r.matchEpsilon then r.deriv a * s + s.deriv a else r.deriv a * s) =
      pder (r * s) a
    rw [pder_mul]
    split_ifs <;> simp only [pset, ihr, ihs]
  | star r ihr =>
    change pset (r.deriv a * star r) = _
    simp only [pset, ihr, pder]

end RegularExpression
