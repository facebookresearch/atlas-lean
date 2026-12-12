/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.FLT.Basic

@[expose] public section

namespace MetaMathlibExt

/-- **Fermat's equation at exponent seven.** For all nonzero natural numbers `a`, `b`, and `c`,
`a ^ 7 + b ^ 7 ≠ c ^ 7`.

Source: Anthropic, [`fermatLastTheoremSeven`](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_fermatLastTheoremSeven.lean#L5).
The [proof route](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/PROOF-PATH.md)
uses `fermatLastTheoremFor_of_regular` and `IsCyclotomicExtension.Rat.seven_pid`. -/
public theorem_wanted fermatLastTheoremSevenWanted : FermatLastTheoremFor 7

end MetaMathlibExt
