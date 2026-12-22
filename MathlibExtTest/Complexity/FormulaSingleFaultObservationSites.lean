/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.FormulaSingleFaultObservationSites
public meta import MathlibExt.Complexity.FormulaSingleFaultObservationSites

open FormulaFault Form
private def t : Form Bool := gate (· && ·) (leaf true) (leaf false)
#guard live id t == {[],[true]}
#guard force id true t [true]
#guard !(force id true t [true,false])
#guard force id true t []
#guard !(force id false t [false])
