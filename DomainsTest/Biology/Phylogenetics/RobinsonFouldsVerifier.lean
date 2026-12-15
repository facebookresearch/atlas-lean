/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.RobinsonFouldsRawChecker

/-!
# Regression tests for the exact raw Robinson–Foulds checker

A three-vertex path has a degree-two internal vertex. Its two edges yield
repeated split sides on the leaf set, and a consistent reversal is allowed
when its endpoint labels agree. A singleton tests the zero-filling defaults
and the interpretation of a signed zero threshold.
-/

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.Tests

open MetaMathlibExt BitstringEncoding

private def single : TreeCode := ([37], [])
private def singleAudit : RawTreeAudit := (0, [], [], [])
private def singleWitness : RawDistanceAudit := (singleAudit, singleAudit, [52])

-- There are no degree-one vertices: the unused row value need not be a vertex.
example : rawAuditCheck (bitEncode ((single, single, true, 0) : Instance))
    (bitEncode singleWitness) = true := by decide

-- A genuinely negative threshold rejects even when the RF distance is zero.
example : rawAuditCheck (bitEncode ((single, single, true, 1) : Instance))
    (bitEncode singleWitness) = false := by decide

-- The same raw record with an out-of-range root is rejected.
example : rawAuditCheck (bitEncode ((single, single, false, 0) : Instance))
    (bitEncode (((1, [], [], []), singleAudit, [52]) : RawDistanceAudit)) = false := by decide

-- Write the original nested product frames, leaving the two threshold payloads raw.
private def withRawThreshold (sign magnitude : List Bool) : List Bool :=
  delimit (bitEncode single) ++ delimit (bitEncode single) ++ delimit sign ++ magnitude

-- The total decoder treats the noncanonical all-false word as a positive magnitude.
-- A negative sign with this word therefore differs from a signed canonical zero.
example : rawAuditCheck (withRawThreshold (bitEncode true) [false, false, false])
    (bitEncode singleWitness) = false := by decide

-- A malformed Bool word still rejects, regardless of the interpreted magnitude.
example : rawAuditCheck (withRawThreshold [true, false] [])
    (bitEncode singleWitness) = false := by decide

private def pathTree : TreeCode := ([7, 3, 7], [(0, 1), (1, 2)])

private def pathAudit : RawTreeAudit :=
  (0, [0, 1, 2], [0, 0, 1],
    [0, 0, 0, 0, 1, 1, 0, 0, 0,
     1, 0, 0, 0, 0, 0, 0, 0, 1,
     0, 0, 0, 1, 1, 0, 0, 0, 0])

-- Opposite copies of the repeated label may match; the nonleaf row is ignored.
example : rawAuditCheck (bitEncode ((pathTree, pathTree, true, 0) : Instance))
    (bitEncode ((pathAudit, pathAudit, [2, 99, 0]) : RawDistanceAudit)) = true := by decide

-- A truncated product frame is not a certificate for the same instance.
example : rawAuditCheck (bitEncode ((pathTree, pathTree, false, 0) : Instance)) [] = false := by
  decide

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.Tests
