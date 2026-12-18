/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.LoopFlippingTemplateS24

@[expose] public section

namespace LoopFlippingTemplateS24Test

open Domains.Biology.Biophysics.LoopFlippingSymmetries.TemplateGeometry
open MathlibExt.Topology.ConwayKnotShared.KnotTheory

/-- The concrete source template before the hook turn is a genuine polygonal knot. -/
example : rrPosZeroZero.IsSimple := rrPosZeroZero_isSimple

/-- The concrete source template after the hook turn is a genuine polygonal knot. -/
example : rlPosZeroNegOne.IsSimple := rlPosZeroNegOne_isSimple

/-- The explicit Figure S24 move is an unoriented ambient isotopy of polygonal knots. -/
example : rrPosZeroZero.Isotopic rlPosZeroNegOne :=
  rrPosZeroZero_isotopic_rlPosZeroNegOne

end LoopFlippingTemplateS24Test
