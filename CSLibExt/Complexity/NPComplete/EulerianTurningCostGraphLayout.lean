/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackWords

/-!
# Stack addresses for the graph emitter

The input occupies the prepared-formula and name-table slots. Five edge passes share their
reverse row accumulator, and the cost pass has its own. Each phase has dedicated temporary
registers, so its bounded run can be composed without assuming that an earlier phase erased a
register it still owns.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function
open Cslib.Complexity.PolynomialEncoding StackWords

-- Persistent results: sizes 17, ring vertices 18, reverse edges 19, clause terminals 20,
-- width 21, schedule 22, output base 23, binary vertex count 24, reverse costs 25,
-- forward edges and costs 26–27, final output 28. All additional slots are local work.
abbrev GraphReg := Fin 171
abbrev GraphStore := Store GraphReg
abbrev GraphCode := Program GraphReg Unit

-- Enumerate a fixed ordered set of distinct stacks.
def graphLayoutOf (xs : List GraphReg) (h : xs.Nodup) : Fin xs.length ↪ GraphReg :=
  ⟨xs.get, h.injective_get⟩

-- Match the width dispatcher's original slot numbering exactly.
def graphPrepLayout : Fin 17 ↪ GraphReg := Fin.castLEEmb (by decide)

-- Compact names, occurrence names, and the three persistent outputs of ring generation.
def graphRingLayout : Fin 21 ↪ GraphReg :=
  graphLayoutOf [12, 11, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44,
    17, 45, 18, 19] (by decide)

-- The forward flattened formula is moved from 71 to 46.
def graphFlattenLayout : Fin 4 ↪ GraphReg := graphLayoutOf [15, 47, 48, 71] (by decide)

-- The label scan leaves its reverse labels at 49 and the final prefix table at 50.
def graphLabelLayout : Fin 27 ↪ GraphReg :=
  graphLayoutOf [46, 47, 48, 49, 12, 17, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
    60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70] (by decide)

-- The clause writer consumes a copy at 72, retaining the membership table at 20.
def graphClauseLayout : Fin 13 ↪ GraphReg :=
  graphLayoutOf [72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 19] (by decide)

-- The width scan consumes a copy of the size table at 85.
def graphWidthLayout : Fin 4 ↪ GraphReg := graphLayoutOf [85, 86, 87, 21] (by decide)

-- The fixed switch schedule lives at 22 until the wire writer consumes it.
def graphScheduleLayout : Fin 13 ↪ GraphReg :=
  graphLayoutOf [21, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 22] (by decide)

-- The wire writer advances the right base using the original ring count copied to 100.
def graphWireLayout : Fin 22 ↪ GraphReg :=
  graphLayoutOf [100, 101, 102, 23, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113,
    19, 114, 115, 116, 21, 22, 117] (by decide)

-- The spoke writer consumes a size copy and shares the ring count and clause table.
def graphSpokeLayout : Fin 20 ↪ GraphReg :=
  graphLayoutOf [119, 120, 121, 18, 122, 20, 19, 123, 124, 125, 126, 127, 128, 129, 130,
    131, 132, 133, 134, 135] (by decide)

-- The cap writer gets half the even width at 137 and the exact wire output base at 23.
def graphCapLayout : Fin 11 ↪ GraphReg :=
  graphLayoutOf [137, 138, 23, 139, 140, 141, 142, 143, 144, 145, 19] (by decide)

-- The cost writer consumes a size copy at 166; 152 holds the unit numerator.
def graphCostLayout : Fin 20 ↪ GraphReg :=
  graphLayoutOf [148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 25, 159, 160,
    161, 162, 163, 164, 165, 166] (by decide)

-- The last two phases convert the vertex count and frame the three raw fields.
def graphVertexLayout : Fin 4 ↪ GraphReg := graphLayoutOf [23, 168, 24, 169] (by decide)
def graphTupleLayout : Fin 5 ↪ GraphReg := graphLayoutOf [24, 26, 27, 170, 28] (by decide)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
