/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/birkhoff.v` (math-comp/fourcolor):
Copyright (c) 2006-2015 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier

`theories/proof/contract.v` (math-comp/fourcolor):
Copyright (c) 2006-2015 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.BirkhoffValid
public import MathlibExt.Combinatorics.FourColor.Contract

/-!
# Consequences of Birkhoff's theorem for minimal counterexamples

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, files
`birkhoff.v` and `contract.v`).

Birkhoff's theorem (`MinimalCounterExample.birkhoffProperty`) discharges the hypothesis
`BirkhoffProperty` of the results of `MathlibExt.Combinatorics.FourColor.Birkhoff` and
`MathlibExt.Combinatorics.FourColor.Contract`.

## Main statements

* `Hypermap.MinimalCounterExample.birkhoff`: a minimal counterexample has `BirkhoffProperty`.
* `Hypermap.MinimalCounterExample.toPlainCubicPentagonal`: a minimal counterexample is plain,
  cubic and pentagonal (Gonthier's `minimal_counter_example_is_plain_cubic_pentagonal`).
* `Hypermap.MinimalCounterExample.contract_coloring`: a valid contract of a minimal
  counterexample has a contract colouring (Gonthier's `contract_coloring`).
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace Hypermap

variable {G : Hypermap}

/-- A minimal counterexample has `BirkhoffProperty` (Gonthier's `Birkhoff`). -/
theorem MinimalCounterExample.birkhoff (hG : G.MinimalCounterExample) : G.BirkhoffProperty :=
  hG.birkhoffProperty

/-- Every face of a minimal counterexample has at least five darts (Gonthier's `min_arity`). -/
theorem MinimalCounterExample.min_arity (hG : G.MinimalCounterExample) (x : G.Dart) :
    4 < G.arity x :=
  Hypermap.min_arity hG hG.birkhoff x

/-- A minimal counterexample is plain, cubic and pentagonal (Gonthier's coercion
`minimal_counter_example_is_plain_cubic_pentagonal`). -/
theorem MinimalCounterExample.toPlainCubicPentagonal (hG : G.MinimalCounterExample) :
    G.PlainCubicPentagonal :=
  hG.toPlainCubicPentagonal_of_birkhoff hG.birkhoff

/-- A valid contract of a minimal counterexample has a contract colouring (Gonthier's
`contract_coloring`). -/
theorem MinimalCounterExample.contract_coloring (hG : G.MinimalCounterExample)
    {r cc : List G.Dart} (hv : G.ValidContract r cc) : G.CcColorable cc :=
  hG.contract_coloring_of_birkhoff hG.birkhoff hv

end Hypermap

end MetaMathlibExt.FourColor
