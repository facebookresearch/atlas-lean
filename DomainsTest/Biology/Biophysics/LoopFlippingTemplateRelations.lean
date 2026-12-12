/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.LoopFlippingTemplateRelations

@[expose] public section

namespace LoopFlippingTemplateRelationsTest

open Domains.Biology.Biophysics.LoopFlippingSymmetries
open Domains.Biology.Biophysics.LoopFlippingSymmetries.TemplateFamily
open MathlibExt.Topology.ConwayKnotShared.KnotTheory

/-- Figure S24 turns the green loop from either source chart. -/
example (c : Configuration) :
    (closedTemplate c).Isotopic
      (closedTemplate ⟨c.crossing, c.red, c.green.turn⟩) :=
  closedTemplate_isotopic_turnGreen c

/-- Figure S23 exchanges the two source loops by a genuine ambient isotopy. -/
example (c : Configuration) :
    (closedTemplate c).Isotopic (closedTemplate c.exchange) :=
  closedTemplate_isotopic_exchange c

/-- Projection-plane reflection carries a template image exactly to its mirror image. -/
example (c : Configuration) :
    reflectDepth '' (closedTemplate c).image = (closedTemplate c.mirror).image :=
  reflectDepth_closedTemplate_image c

/-- The existing coordinate theorem is instantiated by genuine geometric ambient knot types. -/
example {e : Crossing} {a b : ℤ} {x y : Configuration}
    (hx : x ∈ family e a b) (hy : y ∈ family e a b) :
    geometricType y = geometricType x ∧
      geometricType y.mirror = mirrorGeometricType (geometricType x) :=
  geometric_sixteenfold_equivalence hx hy

end LoopFlippingTemplateRelationsTest
