/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.SymbolicDynamics.SFTPresentation

@[expose] public section

open SymbolicDynamics.FullShift SymbolicDynamics.GroupSubshift

namespace MathlibExt.Dynamics.SubshiftsOfFiniteTypeWanted

/-- A finite alphabet of natural numbers and finitely many forbidden word patterns present
the closed, shift-invariant set of configurations avoiding those patterns at every group element.
Such a subshift is of finite type, and forbidding the empty pattern presents the empty subshift.
Invariance can be checked on the finite symmetric generating alphabet. For the standard generators
of `ℤ^d`, these are the positive and negative coordinate shifts. Over an inhabited alphabet the
presentation also gives finitely many patterns on group coordinates, hence the usual lattice SFT.

Here `Γ` supplies finite symmetric generators and their `Subgroup.closure` condition;
`Γ.evalWord` multiplies letters in order. `WordPattern.AppearsAt` means
`x (g * Γ.evalWord w) = p.colour w` on the finite word support. The configuration space carries
the product of discrete alphabet topologies, with `leftShift g x h = x (g⁻¹ * h)`.
The imported `IsMorphism`, `IsConjugacy`, and `IsFactorMap` use continuous equivariant maps,
bijective morphisms, and surjective morphisms, respectively. The finite forbidden family is stored
as a list; its order and repetitions do not affect avoidance. No finite presentation of the group
or decision procedure for its word problem is assumed. The inhabited-alphabet condition is only
needed for Mathlib's default-padded group-coordinate patterns; empty alphabets are allowed in the
SFT presentation and empty-subshift clauses.

Source: N. Carrasco-Vargas, "On a Rice theorem for dynamical properties of SFTs on groups",
Archiv der Mathematik 124 (2025), no. 6, 591–603, arXiv:2401.10347v3, §2, Definition 2.1,
https://doi.org/10.1007/s00013-025-02125-x. -/
public theorem_wanted subshiftsOfFiniteType_spec
    (G S : Type*) [Group G] [Finite S]
    (Γ : GeneratingAlphabet G S) (P : SFTPresentation S) :
    (∀ x : G → (↑P.alphabet : Set ℕ),
      x ∈ (P.toSubshift Γ).carrier ↔
        ∀ p ∈ P.forbidden, ∀ g : G, ¬ p.AppearsAt Γ x g) ∧
    (IsClosed (P.toSubshift Γ).carrier ∧
      ∀ g : G, Set.MapsTo (leftShift g) (P.toSubshift Γ).carrier
        (P.toSubshift Γ).carrier) ∧
    SFTPresentation.IsFiniteType Γ P.alphabet (P.toSubshift Γ) ∧
    ((SFTPresentation.mk P.alphabet [WordPattern.empty]).toSubshift Γ).carrier = ∅ ∧
    (∀ X : Set (G → (↑P.alphabet : Set ℕ)),
      (IsClosed X ∧ ∀ g : G, Set.MapsTo (leftShift g) X X) ↔
        (IsClosed X ∧ ∀ s : S, Set.MapsTo (leftShift (Γ.val s)) X X)) ∧
    (∀ [Inhabited (↑P.alphabet : Set ℕ)],
      ∃ F : Finset (Pattern (↑P.alphabet : Set ℕ) G),
        (P.toSubshift Γ).carrier = mulForbidden (↑F : Set (Pattern (↑P.alphabet : Set ℕ) G)))

end MathlibExt.Dynamics.SubshiftsOfFiniteTypeWanted
