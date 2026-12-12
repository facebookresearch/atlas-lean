/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.CancerGenomics.CopyNumberProfileTransformation

@[expose] public section

namespace WantedExt.Biology.CopyNumberProfileWanted

open Domains.Biology.CancerGenomics.CopyNumberProfileTransformation

open Classical in
/-- For fixed `f`, decode the input as two profiles `u`, `v` and a budget `k`, reading each unary
natural-number field by its bit length. Reject a failed parse. Accept exactly when the profiles
are nonempty and equally long, both are positive if `positiveOnly` is set, and their minimum
transformation cost is at most `k`, allowing only deletions if `deletionsOnly` is set. The cost
and distance are those of the shared copy-number model; allowing only deletions gives every event
with a nonnegative increment cost `⊤`. -/
noncomputable def unaryTransformationProblem (f : CostFunction)
    (positiveOnly deletionsOnly : Bool) : Cslib.Complexity.DecisionProblem := by
  letI : MetaMathlibExt.BitstringEncoding ℕ :=
    { toEncoding := Computability.unaryEncodingNat }
  exact fun bits =>
    match MetaMathlibExt.BitstringEncoding.bitDecode
        (α := List ℕ × List ℕ × ℕ) bits with
    | none => false
    | some (u, v, k) => decide (
        0 < u.length ∧ u.length = v.length ∧
        (positiveOnly = true → ∀ c ∈ u ++ v, 0 < c) ∧
        distance (fun x => if deletionsOnly = true ∧ 0 ≤ x.2 then ⊤ else f x)
          (fun i : Fin u.length => u.getD i 0) (fun i => v.getD i 0) ≤ (k : ℕ∞))

/-- **Strong NP-hardness of copy-number profile transformation, unary form.** For every fixed
deletion-permissive unit-cost function, deciding whether the minimum transformation cost is at
most the given budget is NP-hard with all numerical inputs encoded in unary, for each choice of
restricting both input profiles to positive entries and restricting all events to deletions. The
profiles are nonempty and have equal dimensions, and the cost function is a parameter, not
encoded input. This is the unary-encoding counterpart of
`boundedTransformationDec_stronglyNPHard` in
`WantedExt.Biology.CancerGenomics.CopyNumberProfileTransformationWanted`, which states the
binary-encoded problem restricted to polynomially bounded copy numbers.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21(Suppl 2):198 (2020), Theorem 1.
https://doi.org/10.1186/s12864-020-6611-3 -/
public theorem_wanted stronglyNPHard_transformation (f : CostFunction)
    (hunit : IsUnitCost f) (hdeletion : IsDeletionPermissive f)
    (positiveOnly deletionsOnly : Bool) :
    Cslib.Complexity.NPHard (unaryTransformationProblem f positiveOnly deletionsOnly)

end WantedExt.Biology.CopyNumberProfileWanted
