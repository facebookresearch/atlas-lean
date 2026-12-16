/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterRejectRuns

/-! # Arbitrary cut-off unary endpoint tests -/

open Turing MetaMathlibExt.TM2Program Cslib.Complexity.Karp
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

example (x z : List Bool) (hx : x ≠ [])
    (hr : Cslib.CookLevin.readUnaryLength x = none) (v : Bool) :
    Run prog (x.length + 1) ⟨some (.edgeRead true), v, edgeState 3 12 0 0 x z⟩
      ⟨some .done, true, edgeState 3 12 x.length 0 [] z⟩ :=
  run_first_parse_none 3 12 x z hx hr v

example (x z : List Bool) (hr : Cslib.CookLevin.readUnaryLength x = none) (v : Bool) :
    Run prog (x.length + 1) ⟨some .secondRead, v, edgeState 3 12 1 0 x z⟩
      ⟨some .done, true, edgeState 3 12 1 x.length [] z⟩ :=
  run_second_parse_none 3 12 1 x z hr v
