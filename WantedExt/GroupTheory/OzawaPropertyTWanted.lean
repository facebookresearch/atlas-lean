/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib
public import WantedExt.GroupTheory.OnPropertyTWanted

@[expose] public section

namespace MathlibExt.GroupTheory.OzawaPropertyTWanted
/-!
# Ozawa's sum-of-squares characterization of property (T)

We formalise the statement of Ozawa's characterization of Kazhdan's property (T) for finitely
generated groups via sums of hermitian squares in the real group ring.
-/

set_option autoImplicit false

namespace OzawaPropertyT

open scoped Pointwise

open MathlibExt.GroupTheory.OnPropertyTWanted

def KazhdanPropertyT (G : Type*) [Group G] : Prop :=
  ∃ Q : Finset G, ∃ ε : ℝ, ε > 0 ∧
    ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (ρ : G →* (E ≃ₗᵢ[ℂ] E)),
      (∃ v : E, ‖v‖ = 1 ∧ ∀ g ∈ Q, ‖(ρ g) v - v‖ < ε) →
        ∃ w : E, w ≠ 0 ∧ ∀ g : G, (ρ g) w = w

/--
**Ozawa's sum-of-squares characterization of property (T).** Let $G$ be a finitely generated
group with finite symmetric generating set $S \subseteq G$, and let
$\Delta_S = |S| - \sum_{s \in S} s \in \mathbb{R}[G]$ be its group-ring Laplacian. Then $G$ has
Kazhdan's property (T) — witnessed by a Kazhdan pair, so that every unitary representation of $G$
on a complex Hilbert space with an almost invariant unit vector has a nonzero invariant
vector — if and only if there exist $\lambda > 0$ and
$\xi_1, \dots, \xi_k \in \mathbb{R}[G]$ with
$\Delta_S^2 - \lambda \Delta_S = \sum_i \xi_i^* \xi_i$, where $\xi \mapsto \xi^*$ is the
involution extending inversion on $G$. The finite generation hypothesis is kept to match the
source; it also follows from the finite generating set via `Group.fg_iff`.

Source: Narutaka Ozawa, *Noncommutative real algebraic geometry of Kazhdan's property (T)*,
Journal of the Institute of Mathematics of Jussieu 15 (2016), 85–90,
[DOI 10.1017/S1474748014000309](https://doi.org/10.1017/S1474748014000309), Main Theorem.
-/
public theorem_wanted ozawa_propertyT_iff_sum_of_squares {G : Type*} [Group G]
    (hFG : Group.FG G) (S : Finset G)
    (hS_symm : (S : Set G)⁻¹ = S)
    (hS_gen : Subgroup.closure (S : Set G) = ⊤) :
    KazhdanPropertyT G ↔ ∃ Λ : ℝ, Λ > 0 ∧
      ∃ ξ : Finset (MonoidAlgebra ℝ G),
        OnPropertyT.Laplacian S ^ 2 - Λ • OnPropertyT.Laplacian S =
          ∑ ξi ∈ ξ, OnPropertyT.groupRingInvolution ξi * ξi

end OzawaPropertyT

end MathlibExt.GroupTheory.OzawaPropertyTWanted
