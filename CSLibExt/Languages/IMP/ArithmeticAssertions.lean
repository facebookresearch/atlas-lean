/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.IMP.ArithmeticSignature
public import CSLibExt.Languages.IMP.Hoare

/-!
# First-order arithmetic as an assertion language

Cook's assertion language is first-order arithmetic over the integers. An integer store assigns
values to free variables, and satisfaction is truth in the standard integer model at that
assignment. The interpretation as an IMP assertion uses the same rule after embedding the
natural-number store into the integers. Quantifiers still range over all integers.

## References

- Stephen A. Cook, *Soundness and Completeness of an Axiom System for Program Verification*,
  SIAM Journal on Computing 7(1), 1978, pp. 70–90, §2 (signature and expressions), pp. 71–72,
  and §3 (integer interpretation, satisfaction and substitution), pp. 72–73.
-/

public section

namespace Cslib.IMP.ArithmeticLanguage

/-- **First-order arithmetic as an assertion language.** A formula `φ` of `ArithmeticLanguage`
with natural-number variable identifiers determines an IMP assertion. At a state `s` it holds
exactly when `φ` is true in the standard model $\mathbb{Z}$ with each free variable `x` assigned
the integer cast of the stored natural number `s x`. Quantified variables range over all of
$\mathbb{Z}$, not just the natural numbers. The signature has $0$, $1$, $+$, $\cdot$, $<$ and
logical equality; numerical expressions are terms and Boolean expressions are quantifier-free
formulas. Mathlib's substitution replaces free variables simultaneously without capture: map
unchanged variables to themselves. Source: Stephen A. Cook, *Soundness and Completeness of an
Axiom System for Program Verification*, §2, pp. 71–72 and §3, pp. 72–73. -/
def toAssertion (φ : ArithmeticLanguage.Formula Nat) : Assertion :=
  fun s => φ.Realize (fun x => (s x : Int))

/-- **Satisfaction of an arithmetic assertion.** At an IMP state `s`, the assertion of `φ`
holds if and only if `φ` is true under the pointwise integer cast of `s` in the standard
integer model. -/
theorem toAssertion_iff_realize (φ : ArithmeticLanguage.Formula Nat) (s : State) :
    toAssertion φ s ↔ φ.Realize (fun x => (s x : Int)) := Iff.rfl

/-- **Coercion of arithmetic formulas to assertions.** The coercion interprets a formula as the
IMP assertion `toAssertion` of that formula. -/
instance instCoeAssertion : Coe (ArithmeticLanguage.Formula Nat) Assertion where
  coe := toAssertion

/-- **Coerced arithmetic assertion.** The coerced formula `φ` is the assertion `toAssertion φ`. -/
theorem coe_eq_toAssertion (φ : ArithmeticLanguage.Formula Nat) :
    instCoeAssertion.coe φ = toAssertion φ := rfl

end Cslib.IMP.ArithmeticLanguage
