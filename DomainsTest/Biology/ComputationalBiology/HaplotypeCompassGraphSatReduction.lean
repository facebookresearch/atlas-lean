/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphSatReduction

/-! # Complete SAT reduction interface and input behavior

These tests retain the exact wanted statement and universal decision correctness. The
malformed and empty-formula cases use the existing SAT-to-coloring map and canonical matrix
encoding, not a substitute graph or a changed input encoding.
-/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Cslib.Complexity.Karp
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget
open WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted

example : IsPolyTime reduceSatMwer := EmitMwer.isPolyTime_reduceSatMwer

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec mwerDec :=
  WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted.satDec_polyManyOneRed_mwer

example (x : List Bool) : Cslib.CookLevin.satDec x = mwerDec (reduceSatMwer x) :=
  satDec_eq_mwerDec_reduceSatMwer x

-- A malformed SAT word maps to the actual fixed K4 graph, not to an unvalidated empty graph.
example : reduceCol [] = noCol := rfl

example : reduceSatMwer [] =
    bitEncode (instanceOfGraph 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) := by
  change reduceMwer (encodeE 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) = _
  simp only [reduceMwer, decodeE_encodeE]
  rw [ite_eq_left (by decide)]

-- The zero-clause SAT encoding retains the three-vertex palette construction.
example : reduceCol (Cslib.CookLevin.encodeCNF []) = encodeE 3 [(1, 2), (0, 2), (0, 1)] := by
  simp only [reduceCol, Cslib.CookLevin.decodeCNF_encodeCNF]
  rfl

example : reduceSatMwer (Cslib.CookLevin.encodeCNF []) =
    bitEncode (instanceOfGraph 3 [(1, 2), (0, 2), (0, 1)]) := by
  have hc : reduceCol (Cslib.CookLevin.encodeCNF []) = encodeE 3 [(1, 2), (0, 2), (0, 1)] := by
    simp only [reduceCol, Cslib.CookLevin.decodeCNF_encodeCNF]
    rfl
  simp only [reduceSatMwer, hc, reduceMwer, decodeE_encodeE]
  rw [ite_eq_left (by decide)]
