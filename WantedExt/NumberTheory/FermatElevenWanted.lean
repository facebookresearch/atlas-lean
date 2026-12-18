/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.FLT.Basic

namespace MetaMathlibExt

@[expose] public section

/-- **Fermat's equation at exponent eleven.** For all nonzero natural numbers
$a$, $b$, and $c$, we have $a^{11} + b^{11} \ne c^{11}$.

Sources:
* ATLAS, the principal-ideal theorem at exponent eleven:
  https://github.com/facebookresearch/atlas-lean/blob/099efaa6aabe39c8022e0f67e7f37ca1c8b8e7c0/MathlibExt/NumberTheory/Cyclotomic/ElevenPid.lean#L222-L226
* Anthropic, `fermatLastTheoremEleven`:
  https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_fermatLastTheoremEleven.lean#L5
* The proof route:
  https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/PROOF-PATH.md
-/
public theorem_wanted fermatEquationEleven : FermatLastTheoremFor 11

end

end MetaMathlibExt
