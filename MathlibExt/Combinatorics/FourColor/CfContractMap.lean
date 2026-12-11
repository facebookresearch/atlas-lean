/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/cfcontract.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.CfMap
public import MathlibExt.Combinatorics.FourColor.CfContract

/-!
# Contracts of configuration maps

The kernel edge transversal of a configuration map and the contract of a configuration as a
list of darts.

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`cfcontract.v`).

## Main definitions

* `MetaMathlibExt.FourColor.ctrenum`: one dart for each kernel edge of `cpmap cp` that a
  contract may select (Gonthier's `ctrenum`).
* `MetaMathlibExt.FourColor.cfcontract`: the contract of a configuration (Gonthier's
  `cfcontract`).
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- **The contract edge transversal** (Gonthier's `ctrenum`): nothing for most steps; the list
of the previous map for `r` steps; for a `y` step (not the first step) the injected node of the
reference dart followed by the injected transversal; for an `h` step the face of the new
reference dart, followed by the injected node of the old reference dart, the old reference
dart and the old transversal. Its length is `ctrmsize cp`. -/
noncomputable def ctrenum : (cp : Cprog) → List (cpmap cp).map.Dart
  | .r _ :: cp => ctrenum cp
  | [.y] => []
  | .y :: cp =>
    (((cpmap cp).map.node (cpmap cp).pt) :: ctrenum cp).map ((cpmap cp).map.icpY (cpmap cp).pt)
  | .h :: cp =>
    ((cpmap cp).map.ecpH (cpmap cp).pt).map.face ((cpmap cp).map.ecpH (cpmap cp).pt).pt ::
      ([(cpmap cp).map.node (cpmap cp).pt, (cpmap cp).pt] ++ ctrenum cp).map
        ((cpmap cp).map.icpH (cpmap cp).pt)
  | _ => []

/-- **The contract of a configuration** (Gonthier's `cfcontract`): the darts of `ctrenum`
selected by `cfcontractMask cf`. -/
noncomputable def cfcontract (cf : Config) : List (cfmap cf).map.Dart :=
  bmask (cfcontractMask cf) (ctrenum cf.prog)

end MetaMathlibExt.FourColor
