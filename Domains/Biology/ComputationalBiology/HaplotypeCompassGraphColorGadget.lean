/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphDecision
public import CSLibExt.Computability.Complexity.Karp.Color

/-! # A three-coloring gadget for compass-graph edge removal

There are three selector SNPs for each graph vertex and one reference SNP. A fragment
covering exactly two SNPs represents an equality or inequality constraint. Vertex gadgets
have twelve such fragments; each nonloop edge contributes nine. The matrix encoding and
the decision language are the existing ones, not a new encoding of MWER.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget

open MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection
  WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted
  Cslib.Complexity.Karp

/-- A unit-cost equality (`same = true`) or inequality constraint between two SNP indices. -/
structure PhaseConstraint where
  /-- The first covered SNP index. -/
  left : ℕ
  /-- The second covered SNP index. -/
  right : ℕ
  /-- Whether the two SNPs must have equal alleles. -/
  same : Bool
  deriving DecidableEq, Repr

/-- The selector for color `c` at graph vertex `v`; SNP `0` is the reference. -/
def site (v c : ℕ) : ℕ := 3 * v + c + 1

/-- A fragment that reads `0` at its first SNP and the prescribed equal or opposite allele
at its second SNP, with holes at every other position. -/
def constraintRow (width : ℕ) (e : PhaseConstraint) : List ℕ :=
  (List.range width).map fun k =>
    if k = e.left then 0 else if k = e.right then (if e.same then 0 else 1) else 2

/-- Two equality constraints to the reference per selector and two inequality constraints
per unordered pair of selectors of a single vertex. -/
def vertexConstraints (v : ℕ) : List PhaseConstraint :=
  [⟨0, site v 0, true⟩, ⟨0, site v 0, true⟩,
   ⟨0, site v 1, true⟩, ⟨0, site v 1, true⟩,
   ⟨0, site v 2, true⟩, ⟨0, site v 2, true⟩,
   ⟨site v 0, site v 1, false⟩, ⟨site v 0, site v 1, false⟩,
   ⟨site v 0, site v 2, false⟩, ⟨site v 0, site v 2, false⟩,
   ⟨site v 1, site v 2, false⟩, ⟨site v 1, site v 2, false⟩]

/-- For an edge `(u,v)`, one equality constraint to the reference per endpoint and color,
and one inequality constraint between the two selectors of each color. -/
def edgeConstraints (e : ℕ × ℕ) : List PhaseConstraint :=
  [⟨0, site e.1 0, true⟩, ⟨0, site e.1 1, true⟩, ⟨0, site e.1 2, true⟩,
   ⟨0, site e.2 0, true⟩, ⟨0, site e.2 1, true⟩, ⟨0, site e.2 2, true⟩,
   ⟨site e.1 0, site e.2 0, false⟩,
   ⟨site e.1 1, site e.2 1, false⟩,
   ⟨site e.1 2, site e.2 2, false⟩]

/-- Nonloop edges, with their original order and multiplicity retained. -/
def nonloops (es : List (ℕ × ℕ)) : List (ℕ × ℕ) := es.filter fun e => e.1 != e.2

/-- All vertex constraints followed by the constraints of the nonloop edges. -/
def constraints (n : ℕ) (es : List (ℕ × ℕ)) : List PhaseConstraint :=
  (List.range n).flatMap vertexConstraints ++ (nonloops es).flatMap edgeConstraints

/-- The actual encoded-matrix instance: `3n+1` SNPs, the two-covered-site fragment rows,
and the removal budget `4n+3m`, where `m` counts nonloop edges with multiplicity. -/
def instanceOfGraph (n : ℕ) (es : List (ℕ × ℕ)) : MinimumErrorCorrectionInstance :=
  (3 * n + 1, (constraints n es).map (constraintRow (3 * n + 1)),
    4 * n + 3 * (nonloops es).length)

/-- The graph-to-MWER map uses the existing unary graph decoder and the existing canonical
matrix encoding. Every endpoint is validated, including the endpoints of loops. Valid loops
are ignored, matching the simple-graph semantics of `col3Dec`. Undecodable words and
out-of-range endpoints are sent to the empty word. -/
def reduceMwer (x : List Bool) : List Bool :=
  match decodeE x with
  | none => []
  | some (n, es) =>
    if es.all (fun e => decide (e.1 < n ∧ e.2 < n)) then
      MetaMathlibExt.BitstringEncoding.bitEncode (instanceOfGraph n es)
    else []

/-- MWER rejects the empty word. -/
theorem mwerDec_nil : mwerDec [] = false := rfl

/-- The constructed rows have their declared width and use only `0,1,2`. -/
theorem instanceOfGraph_wellFormed (n : ℕ) (es : List (ℕ × ℕ)) :
    WellFormed (instanceOfGraph n es) := by
  intro r hr
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hr
  refine ⟨by simp [constraintRow, instanceOfGraph], ?_⟩
  intro a ha
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha
  split_ifs <;> simp

/-- The cost of a unit equality or inequality constraint under a phasing. -/
def constraintCost (h : ℕ → Bool) (e : PhaseConstraint) : ℕ :=
  if (h e.left == h e.right) == e.same then 0 else 1

/-- The sum of the unit constraint costs, with repeated constraints counted separately. -/
def constraintListCost (h : ℕ → Bool) (es : List PhaseConstraint) : ℕ :=
  (es.map (constraintCost h)).sum

/-- A color is selected when its SNP differs from the reference SNP. -/
def IsSelected (h : ℕ → Bool) (v c : ℕ) : Prop := h (site v c) ≠ h 0

/-- Exactly one of a vertex's three colors is selected. -/
def IsOneHot (h : ℕ → Bool) (v : ℕ) : Prop :=
  (IsSelected h v 0 ∧ ¬ IsSelected h v 1 ∧ ¬ IsSelected h v 2) ∨
    (¬ IsSelected h v 0 ∧ IsSelected h v 1 ∧ ¬ IsSelected h v 2) ∨
    (¬ IsSelected h v 0 ∧ ¬ IsSelected h v 1 ∧ IsSelected h v 2)

/-- The endpoints of an edge do not select a common color. -/
def HasDifferentSelectedColors (h : ℕ → Bool) (u v : ℕ) : Prop :=
  ¬ (IsSelected h u 0 ∧ IsSelected h v 0) ∧
    ¬ (IsSelected h u 1 ∧ IsSelected h v 1) ∧
    ¬ (IsSelected h u 2 ∧ IsSelected h v 2)

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget
