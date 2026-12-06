/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Data.ENat.Lattice

@[expose] public section

namespace WantedExt.Biology.CopyNumberProfileWanted

/-- A finite copy-number vector; its dimension is its list length. -/
abbrev Profile := List ℕ

/-- Event costs take values in the positive extended natural numbers. -/
abbrev CostFunction := ℕ → ℤ → {c : ℕ∞ // 0 < c}

/-- An interval event with one-based endpoints and an integer increment. -/
structure Event where
  first : ℕ
  last : ℕ
  delta : ℤ

/-- A nonempty interval within the profile and a nonzero increment. -/
def ValidEvent (n : ℕ) (e : Event) : Prop :=
  1 ≤ e.first ∧ e.first ≤ e.last ∧ e.last ≤ n ∧ e.delta ≠ 0

/-- Saturation at zero acts only on positive entries, so zeros cannot be regained. -/
def applyEvent (u : Profile) (e : Event) : Profile :=
  u.mapIdx fun i (c : ℕ) =>
    if e.first ≤ i + 1 ∧ i + 1 ≤ e.last ∧ 0 < c then
      Int.toNat ((c : ℤ) + e.delta)
    else c

/-- The maximum coordinate cost on the event's interval. -/
noncomputable def eventCost (f : CostFunction) (u : Profile) (e : Event) : ℕ∞ :=
  ⨆ i : Fin u.length, ⨆ (_ : e.first ≤ i.val + 1 ∧ i.val + 1 ≤ e.last),
    (f u[i.val] e.delta).val

/-- Events are applied in list order. -/
def applyEvents (u : Profile) : List Event → Profile
  | [] => u
  | e :: es => applyEvents (applyEvent u e) es

/-- Sequence costs are evaluated on the profile present before each event. -/
noncomputable def sequenceCost (f : CostFunction) (u : Profile) : List Event → ℕ∞
  | [] => 0
  | e :: es => eventCost f u e + sequenceCost f (applyEvent u e) es

/-- Valid events, with an optional restriction to negative increments. -/
def Admissible (n : ℕ) (deletionsOnly : Bool) (es : List Event) : Prop :=
  ∀ e ∈ es, ValidEvent n e ∧ (deletionsOnly = true → e.delta < 0)

/-- Minimum transformation cost; an empty set of transformations has distance infinity. -/
noncomputable def distance (f : CostFunction) (deletionsOnly : Bool)
    (u v : Profile) : ℕ∞ :=
  ⨅ es : List Event,
    ⨅ (_ : Admissible u.length deletionsOnly es ∧ applyEvents u es = v),
      sequenceCost f u es

/-- Every coordinate cost is either one or infinity. -/
def UnitCost (f : CostFunction) : Prop :=
  ∀ c δ, (f c δ).val = 1 ∨ (f c δ).val = ⊤

/-- Every deletion, of any magnitude and at any copy number, costs one. -/
def DeletionPermissive (f : CostFunction) : Prop :=
  ∀ c δ, δ < 0 → (f c δ).val = 1

/-- The transformation language with unary numerical inputs and a fixed cost function.
Products and lists use the canonical self-delimiting bitstring encodings. Profiles must be
nonempty and have equal dimensions; malformed encodings are rejected. The optional positivity
restriction applies to both input profiles. -/
noncomputable def unaryTransformationProblem (f : CostFunction)
    (positiveOnly deletionsOnly : Bool) : Cslib.Complexity.DecisionProblem := by
  letI : MetaMathlibExt.BitstringEncoding ℕ :=
    { toEncoding := Computability.unaryEncodingNat }
  classical
  exact fun bits =>
    match MetaMathlibExt.BitstringEncoding.bitDecode
        (α := Profile × Profile × ℕ) bits with
    | none => false
    | some (u, v, k) => decide (
        0 < u.length ∧ u.length = v.length ∧
        (positiveOnly = true → ∀ c ∈ u ++ v, 0 < c) ∧
        distance f deletionsOnly u v ≤ (k : ℕ∞))

/-- **Strong NP-hardness of copy-number profile transformation.** For every fixed
deletion-permissive unit-cost function, deciding whether the minimum transformation cost
is at most the given budget is NP-hard even with all numerical inputs encoded in unary.
This states strong NP-hardness, including each choice of restricting both input profiles
to positive entries and restricting all events to deletions. The finite profiles are
nonempty and have equal dimensions. The cost function is a parameter, not encoded input.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21(Suppl 2):198 (2020), Theorem 1.
https://doi.org/10.1186/s12864-020-6611-3 -/
public theorem_wanted stronglyNPHard_transformation (f : CostFunction)
    (hunit : UnitCost f) (hdeletion : DeletionPermissive f)
    (positiveOnly deletionsOnly : Bool) :
    Cslib.Complexity.NPHard (unaryTransformationProblem f positiveOnly deletionsOnly)

end WantedExt.Biology.CopyNumberProfileWanted
