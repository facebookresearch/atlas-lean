/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_fermatLastTheoremSeven.lean` and `P2M/Sol/S_fermatLastTheoremSeven.lean`
(Anthropic, https://github.com/anthropics/fermats-last-theorem at
`6e837e75355538c7f80bab5b956861e86c4eacc2`):
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Anthropic (project attribution; no per-file author list).
Adapted portion: the exponent-seven statement and its class-number-one proof route.
-/

module

public import Mathlib.NumberTheory.FLT.Basic
import MathlibExt.NumberTheory.Cyclotomic.SevenPid
import MathlibExt.NumberTheory.FLT.Regular

/-!
# Fermat's Last Theorem at exponent seven

The ring of integers of the seventh cyclotomic field is principal, so its class number is
one. Since `7` is an odd prime not dividing that class number, Kummer's theorem for regular
primes (Kummer 1850) rules out solutions in nonzero natural numbers. The exponent-seven case
itself goes back to Lamé (1840).

## References

* G. Lamé, *Mémoire d'analyse indéterminée, démontrant que l'équation x⁷ + y⁷ = z⁷ est
  impossible en nombres entiers*, J. Math. Pures Appl. (1) 5 (1840), 195–211.
  https://www.numdam.org/item/JMPA_1840_1_5__195_0/
* E. E. Kummer, *Allgemeiner Beweis des Fermat'schen Satzes, dass die Gleichung
  x^λ + y^λ = z^λ durch ganze Zahlen unlösbar ist, …*, J. Reine Angew. Math. 40 (1850),
  130–138: the theorem for regular primes used here.
* Anthropic, [*Fermat's Last Theorem*, exponent-seven statement][flt7], line 5;
  [exponent-seven proof][proof7], lines 11–15, and [proof route, §3][route].
* `MathlibExt.NumberTheory.FLT.Eleven` uses the analogous argument at exponent eleven.

[flt7]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_fermatLastTheoremSeven.lean#L5
[proof7]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_fermatLastTheoremSeven.lean#L11-L15
[route]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/PROOF-PATH.md
-/

namespace MetaMathlibExt

/-- **Fermat's equation at exponent seven.** For all nonzero natural numbers `a`, `b`, and `c`,
`a ^ 7 + b ^ 7 ≠ c ^ 7`.

Source: G. Lamé, J. Math. Pures Appl. (1) 5 (1840), 195–211 (the exponent-seven case); the
Lean statement follows Anthropic, [*Fermat's Last Theorem*, exponent-seven statement](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_fermatLastTheoremSeven.lean#L5), line 5. -/
public theorem fermatLastTheoremSeven : FermatLastTheoremFor 7 := by
  let K := CyclotomicField 7 ℚ
  have : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ
  have hclass : NumberField.classNumber K = 1 :=
    NumberField.classNumber_eq_one_iff.mpr (IsCyclotomicExtension.Rat.seven_pid K)
  apply fermatLastTheoremFor_of_regular (p := 7) (by decide) (by decide) K
  rw [hclass]
  decide

end MetaMathlibExt
