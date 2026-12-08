/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.SetTheory.Cardinal.LargeCardinal.NormalFineUltrafilter

@[expose] public section

open Cardinal

namespace MetaMathlibExt

/-- **Supercompact cardinal.** The supercompactness predicate holds of a cardinal `κ` exactly
when `κ` is uncountable and, for every cardinal `lam ≥ κ`, there is a normal fine ultrafilter
on `powersetCardLT κ lam`. This uses the initial ordinal of `lam` and the existing convention
that fineness includes `κ`-completeness.

See P. Schlicht, *Lecture notes: Advanced topics in mathematical logic*, May 4, 2016,
§1.1, Definition 1.1.19 and Lemma 1.1.20; J. D. Monk, *Notes on Set Theory*, July 22, 2024,
Chapter 26, item 16 of the list of large cardinals. -/
def_wanted IsSupercompact.{u} :
    {P : Cardinal.{u} → Prop // ∀ κ : Cardinal.{u},
      P κ ↔ ℵ₀ < κ ∧ ∀ lam : Cardinal.{u}, κ ≤ lam →
        ∃ U : Ultrafilter (powersetCardLT κ lam), IsNormalFineUltrafilter U}

end MetaMathlibExt

end
