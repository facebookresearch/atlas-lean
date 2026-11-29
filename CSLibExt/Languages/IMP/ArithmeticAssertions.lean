/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.IMP.ArithmeticSignature

/-!
# First-order arithmetic as an assertion language

Cook's assertion language is first-order arithmetic over the integers. A store assigns an
arbitrary integer to each program variable. A formula holds in that store if it is true in the
standard integer model when its free variables are read as program variables. Quantifiers also
range over all integers. Mathlib's terms and quantifier-free formulas serve as the numerical and
Boolean expressions, and its syntax provides simultaneous, capture-avoiding substitution.

## References

- Stephen A. Cook, *Soundness and Completeness of an Axiom System for Program Verification*,
  SIAM Journal on Computing 7(1), 1978, pp. 70–90, §2 (signature and expressions), pp. 71–72,
  and §3 (integer interpretation, satisfaction and substitution), pp. 72–73.
-/

public section

namespace Cslib.IMP.ArithmeticLanguage

/-- **First-order arithmetic as an assertion language.** A formula `φ` of `ArithmeticLanguage`
with natural-number variable identifiers holds in the integer store `s : Nat → Int` when it is
true in the standard model $\mathbb{Z}$ with each free variable `x` assigned `s x`. The store is
arbitrary, and quantified variables range over all integers. The signature has $0$, $1$, $+$,
$\cdot$, $<$ and logical equality; numerical expressions are terms and Boolean expressions are
quantifier-free formulas. Mathlib's substitution replaces free variables simultaneously without
capture: map unchanged variables to themselves. Source: Stephen A. Cook, *Soundness and
Completeness of an Axiom System for Program Verification*, §2, pp. 71–72 and §3, pp. 72–73. -/
def Holds (φ : ArithmeticLanguage.Formula Nat) (s : Nat → Int) : Prop :=
  φ.Realize s

/-- **Realization in an integer store.** A formula holds in `s` if and only if it is realized in
the standard integer model using `s` as the free-variable valuation. -/
theorem holds_iff_realize (φ : ArithmeticLanguage.Formula Nat) (s : Nat → Int) :
    Holds φ s ↔ φ.Realize s := Iff.rfl

end Cslib.IMP.ArithmeticLanguage
