/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/present.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/
module

public import MathlibExt.Combinatorics.FourColor.CfReducible
public import MathlibExt.Combinatorics.FourColor.Configurations

/-!
# The reducibility statement

The statement that all 633 configurations of Robertson, Sanders, Seymour and Thomas are
reducible, as G. Gonthier states it in math-comp/fourcolor, file `present.v`.

## Main definitions

* `MetaMathlibExt.FourColor.reducibility`: every configuration of `theConfigs` is reducible,
  `reducibleInRange 0 theConfigs.length theConfigs`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- **The reducibility statement** (Gonthier's `reducibility`): every configuration of
`theConfigs` is reducible, `reducibleInRange 0 theConfigs.length theConfigs`. -/
def reducibility : Prop := reducibleInRange 0 theConfigs.length theConfigs

/-- **Unfolding the reducibility statement**: it holds exactly when every configuration of
`theConfigs` is reducible. -/
theorem reducibility_iff : reducibility ↔ ∀ cf ∈ theConfigs, cfreducible cf :=
  ⟨forall_cfreducible_of_reducibleInRange, fun h => reducibleInRange_of_forall h _ _⟩

end MetaMathlibExt.FourColor
