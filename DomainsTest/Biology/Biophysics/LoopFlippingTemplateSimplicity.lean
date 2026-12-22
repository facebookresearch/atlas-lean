/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.LoopFlippingTemplateSimplicity

@[expose] public section

namespace LoopFlippingTemplateSimplicityTest

open MathlibExt.Topology.ConwayKnotShared.KnotTheory
open Domains.Biology.Biophysics.LoopFlippingSymmetries
open Domains.Biology.Biophysics.LoopFlippingSymmetries.TemplateFamily

/-- Uniform simplicity is available for every source configuration. -/
example (c : Configuration) : (closedTemplate c).IsSimple :=
  closedTemplate_isSimple c

/-- Regression example covering mixed sides, signs, and nonzero twist parameters. -/
example :
    (closedTemplate ⟨.neg, ⟨.L, -7⟩, ⟨.R, 11⟩⟩).IsSimple :=
  closedTemplate_isSimple _

end LoopFlippingTemplateSimplicityTest
