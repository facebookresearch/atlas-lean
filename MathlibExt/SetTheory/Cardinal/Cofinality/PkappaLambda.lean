/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: Steven Warner
-/
module

public import Mathlib.SetTheory.Ordinal.Basic

@[expose] public section

-- Source: Lean Definition Library (Airtable) records: Logic 55, Logic 56

open Cardinal Ordinal

/-!
# Subsets of $lambda$ of size less than $\kappa$; Club in P_κ(λ)

## References

* Jech (for `powersetCardLT`, `IsClubPowersetCardLT`)
-/

namespace MetaMathlibExt

-- Logic 55: Subsets of $lambda$ of size less than $\kappa$

/-- P_κ(λ) := { x ⊆ λ ∣ |x| < κ } -/
def powersetCardLT.{u} (κ lam : Cardinal.{u}) : Set (Set (Set.Iio lam.ord)) :=
  {x | #x < Cardinal.lift.{u+1} κ}

/-- **Membership in $P_\kappa(\lambda)$.** A subset of the ordinals below $\lambda$ belongs to
$P_\kappa(\lambda)$ exactly when its cardinality is strictly less than $\kappa$. The bound is
lifted to the universe of the ordinal segment. -/
theorem mem_powersetCardLT.{u} {κ lam : Cardinal.{u}} {x : Set (Set.Iio lam.ord)} :
    x ∈ powersetCardLT κ lam ↔ #x < Cardinal.lift.{u + 1} κ :=
  Iff.rfl

-- Logic 56: Club in P_κ(λ)

/-- C ⊆ P_κ(λ) is club iff

1. C is ⊆-cofinal: ∀ x ∈ P_κ(λ)  ∃ y ∈ C  (x ⊆ y), and
1. C is closed under unions of nonempty ⊆-directed subfamilies of size < κ: for every nonempty
   ⊆-directed D ⊆ C with |D| < κ, ⋃ D ∈ C.
-/
structure IsClubPowersetCardLT.{u} (κ lam : Cardinal.{u})
    (C : Set (Set (Set.Iio lam.ord))) : Prop where
  subset : C ⊆ powersetCardLT κ lam
  cofinal : ∀ x ∈ powersetCardLT κ lam, ∃ y ∈ C, x ⊆ y
  closed : ∀ D : Set (Set (Set.Iio lam.ord)), D ⊆ C → D.Nonempty →
    #D < Cardinal.lift.{u+1} κ → DirectedOn (· ⊆ ·) D → (⋃₀ D) ∈ C

end MetaMathlibExt

end
