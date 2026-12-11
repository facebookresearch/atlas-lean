/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/combinatorial4ct.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.txt).
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.TheReducibility
public import MathlibExt.Combinatorics.FourColor.Unavoidability

/-!
# The four color theorem for hypermaps

Ported from G. Gonthier's formal proof of the four color theorem (math-comp/fourcolor, file
`combinatorial4ct.v`).

## Main statements

* `Hypermap.four_color_hypermap`: every planar bridgeless hypermap is four-colorable
  (Gonthier's `four_color_hypermap`).
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace Hypermap

/-- **The four color theorem for hypermaps** (Gonthier's `four_color_hypermap`): every planar
bridgeless hypermap has a face four-coloring. -/
theorem four_color_hypermap (G : Hypermap) (hp : G.Planar) (hb : G.Bridgeless) :
    G.FourColorable :=
  four_color_hypermap_of_no_minimalCounterExample (unavoidability theReducibility) G hp hb

end Hypermap

end MetaMathlibExt.FourColor
