/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.IMP.ArithmeticAssertions
public import CSLibExt.Languages.IMP.Hoare

/-!
# Arithmetic assertions in IMP

IMP stores natural numbers, whereas Cook's assertion language is interpreted over all integers.
To use a formula as an IMP assertion, apply the integer-store interpretation after casting the
IMP store pointwise to integers. This does not change the domain of the formula's quantifiers.

## References

- Stephen A. Cook, *Soundness and Completeness of an Axiom System for Program Verification*,
  SIAM Journal on Computing 7(1), 1978, pp. 70–90, §3 (interpretation and satisfaction), pp. 72–73.
-/

public section

namespace Cslib.IMP.ArithmeticLanguage

/-- **Interpretation of an arithmetic formula as an IMP assertion.** A formula over the
arithmetic signature with natural-number variable identifiers determines the IMP assertion that
it holds in the pointwise integer cast of the IMP store. Only the free variables read from the
store are restricted to nonnegative values; quantifiers still range over all integers. -/
def toAssertion (φ : ArithmeticLanguage.Formula Nat) : Assertion :=
  fun s => Holds φ (fun x => (s x : Int))

/-- **Satisfaction in a cast IMP store.** At an IMP state `s`, the assertion of `φ` holds if and
only if `φ` holds in the integer store assigning `(s x : Int)` to each `x`. -/
theorem toAssertion_iff_holds (φ : ArithmeticLanguage.Formula Nat) (s : State) :
    toAssertion φ s ↔ Holds φ (fun x => (s x : Int)) := Iff.rfl

/-- **Coercion of arithmetic formulas to assertions.** The coercion interprets a formula as the
IMP assertion `toAssertion` of that formula. -/
instance instCoeAssertion : Coe (ArithmeticLanguage.Formula Nat) Assertion where
  coe := toAssertion

/-- **Coerced arithmetic assertion.** The coerced formula `φ` is the assertion `toAssertion φ`. -/
theorem coe_eq_toAssertion (φ : ArithmeticLanguage.Formula Nat) :
    instCoeAssertion.coe φ = toAssertion φ := rfl

end Cslib.IMP.ArithmeticLanguage
