/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DISTANCE-d PARTITION OF POINTS IN THE PLANE is NP-complete

Source:
D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 3 (1982), 182-195,
doi:10.1016/0196-6774(82)90018-9, problem [3] DISTANCE-d PARTITION OF POINTS IN THE PLANE
(reference: S. Burr, private communication; transformation from PLANAR GRAPH 3-COLORABILITY;
the original was not available);
D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 5 (1984), 147-160,
doi:10.1016/0196-6774(84)90045-2, Section 2 (the result "should also be attributed to J. Orlin",
private communication).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.GeometricTravelingSalesmanWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DistanceDPartitionPointsPlane

open GeometricTravelingSalesman (point)

/-!
# DISTANCE-d PARTITION OF POINTS IN THE PLANE is NP-complete

Johnson's column, problem [3]: INSTANCE: finite set `P ⊂ Z × Z` of integer-coordinate points in
the plane, positive integers `d` and `K`. QUESTION: is there a partition `P = P₁ ∪ ⋯ ∪ P_K` such
that if `u` and `v` are distinct points in some set `Pᵢ` of the partition, then the Euclidean
distance `d(u, v) > d`?

Comment there: NP-complete for fixed `K = 3`, also for the rectilinear metric; as a special case
of CHROMATIC NUMBER the problem is solvable in polynomial time for `K ≤ 2`.

The points are a list of distinct points; each point is a pair of integer coordinates, each given
as a pair `(p, q)` of naturals standing for `p - q`, decoded by `GeometricTravelingSalesman.point`
as in `GeometricTravelingSalesmanWanted`. Numbers are in binary. The partition is a surjective
map `c : Fin |P| → Fin K` on the positions of the list, with the nonempty blocks
`Pᵢ = c⁻¹ {i}` (so an instance with `K > |P|` is a no-instance). As the points are distinct,
distinct positions are distinct points. For `d ≥ 0` the
condition `d(u, v) > d` is `d² < (u₁ - v₁)² + (u₂ - v₂)²`, which is how it is written, over `ℤ`.

Membership in NP: the map `c` is a certificate of polynomial size.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- An instance: the points of `P` (each a pair of integer coordinates in positive/negative-part
form), the distance `d` and the number of sets `K`. The raw type is any such triple: each
coordinate is a pair `(p, q)` of naturals read as the integer `p - q` (`point`), so different
pairs can name the same point, the list may name a point more than once, and `d` and `K` may be
`0`; `WellFormed` asks for distinct points (as `point` decodes them), `0 < d` and `0 < K`. -/
abbrev DistanceDPartitionPointsPlaneInstance := List ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ × ℕ

/-- Well-formedness of an instance: the points are distinct, and `d` and `K` are positive. -/
def WellFormed (i : DistanceDPartitionPointsPlaneInstance) : Prop :=
  (i.1.map point).Nodup ∧ 0 < i.2.1 ∧ 0 < i.2.2

/-- Some partition of the points into `K` nonempty sets (a surjective map `c` to `Fin K`) puts
two distinct points in the same set only when their Euclidean distance exceeds `d`:
`d² < (u₁ - v₁)² + (u₂ - v₂)²`. -/
def DistanceDPartitionPointsPlaneFeasible (i : DistanceDPartitionPointsPlaneInstance) : Prop :=
  ∃ c : Fin i.1.length → Fin i.2.2, Function.Surjective c ∧ ∀ a b, a ≠ b → c a = c b →
    (i.2.1 : ℤ) ^ 2 < ((point i.1[a]).1 - (point i.1[b]).1) ^ 2 +
      ((point i.1[a]).2 - (point i.1[b]).2) ^ 2

open Classical in
/-- DISTANCE-d PARTITION OF POINTS IN THE PLANE as a decision problem over bitstrings. -/
noncomputable def distanceDPartitionPointsPlaneDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := DistanceDPartitionPointsPlaneInstance) x with
  | some i => decide (WellFormed i ∧ DistanceDPartitionPointsPlaneFeasible i)
  | none => false

/-- **DISTANCE-d PARTITION OF POINTS IN THE PLANE is NP-complete.** Source: Johnson (1982),
problem [3] (Burr); Johnson (1984), Section 2 (Orlin). -/
public theorem_wanted distanceDPartitionPointsPlane_npComplete :
    distanceDPartitionPointsPlaneDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L distanceDPartitionPointsPlaneDec

end MetaMathlibExt.Complexity.NPComplete.DistanceDPartitionPointsPlane
