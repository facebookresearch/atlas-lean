/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.FLT.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import MathlibExt.NumberTheory.Cyclotomic.ElevenPid
import MathlibExt.NumberTheory.FLT.Regular

/-!
# Fermat's Last Theorem at exponent 11

The ring of integers of the eleventh cyclotomic field is principal, so its class number is
one. Thus `11` is regular, and Kummer's theorem rules out nontrivial solutions.

## References

* [*Fermat's Last Theorem*, Lean statement of the exponent-11 case][flt11]
* [*Fermat's Last Theorem*, proof route, §3][proof-route] (the class-number-one argument)

[flt11]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_fermatLastTheoremEleven.lean#L5
[proof-route]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/PROOF-PATH.md#3-irreducibility
-/

namespace MetaMathlibExt

/-- No nonzero natural numbers `a`, `b`, and `c` satisfy `a ^ 11 + b ^ 11 = c ^ 11`. -/
public theorem fermatLastTheoremEleven : FermatLastTheoremFor 11 := by
  have : IsCyclotomicExtension {11} ℚ (CyclotomicField 11 ℚ) :=
    CyclotomicField.isCyclotomicExtension 11 ℚ
  have hclass : NumberField.classNumber (CyclotomicField 11 ℚ) = 1 :=
    NumberField.classNumber_eq_one_iff.mpr (IsCyclotomicExtension.Rat.eleven_pid _)
  refine fermatLastTheoremFor_of_regular (p := 11) (by decide) (by decide)
    (CyclotomicField 11 ℚ) ?_
  rw [hclass]
  decide

end MetaMathlibExt
