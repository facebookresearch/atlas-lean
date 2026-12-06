/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Security.InformationFlow.LowEquivalence

/-!
# Lattice-based access control

Subjects and objects are the two summands of `S ⊕ O`. The label function `label` is fixed,
representing tranquillity: copying values changes stores, never security labels.
-/

namespace Cslib.Security.InformationFlow

/-- **Lattice-based access control permits only upward information flow.** Security labels
form a finite lattice; dominance is its partial order and joins are least upper bounds.
A user may run any subject whose label is dominated by the user's clearance (`hclearance`).
Reading requires the object's label to be at most the subject's (`hread`). For writing,
`strict = false` selects the liberal star property (the subject's label is at most the object's),
and `strict = true` selects the strict star property (equal labels), as specified by `hwrite`.
Read and write permissions are only constrained by these conditions.

A read copies an object's value into a subject, and a write copies a subject's value into an
object. Both preserve `LowEquiv` at every observer level. Labels are fixed throughout these
updates; this is a statement about the permitted copies, without further execution semantics.

Source: S. Osborn, R. Sandhu and Q. Munawer, "Configuring role-based access control to enforce
mandatory and discretionary access control policies", ACM Transactions on Information and
System Security 3(2):85–106, 2000, Section 3, Definitions 2–5. -/
theorem_wanted latticeBasedAccessControl {U S O SC α : Type*} [Lattice SC] [Finite SC]
    [DecidableEq S] [DecidableEq O]
    (label : S ⊕ O → SC) (clearance : U → SC) (canRun : U → S → Prop)
    (canRead canWrite : S → O → Prop) (strict : Bool)
    (hclearance : ∀ (u : U) (s : S), canRun u s ↔ label (Sum.inl s) ≤ clearance u)
    (hread : ∀ (s : S) (o : O), canRead s o → label (Sum.inr o) ≤ label (Sum.inl s))
    (hwrite : ∀ (s : S) (o : O), canWrite s o →
      if strict then label (Sum.inl s) = label (Sum.inr o)
      else label (Sum.inl s) ≤ label (Sum.inr o)) :
    ∀ (s : S) (o : O) (ℓ : SC) (σ₁ σ₂ : S ⊕ O → α), LowEquiv label ℓ σ₁ σ₂ →
      (canRead s o → LowEquiv label ℓ
        (Function.update σ₁ (Sum.inl s) (σ₁ (Sum.inr o)))
        (Function.update σ₂ (Sum.inl s) (σ₂ (Sum.inr o)))) ∧
      (canWrite s o → LowEquiv label ℓ
        (Function.update σ₁ (Sum.inr o) (σ₁ (Sum.inl s)))
        (Function.update σ₂ (Sum.inr o) (σ₂ (Sum.inl s))))

end Cslib.Security.InformationFlow
