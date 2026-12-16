/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Lifting

/-!
# The lifting criterion for covering spaces

Let `p : E → X` be a covering map, `f : A → X` a continuous map from a path-connected, locally
path-connected space, and `e₀` a point of `E` over `f a₀`. Mathlib's
`IsCoveringMap.existsUnique_continuousMap_lifts_of_range_le` shows that `f` has a unique lift
taking `a₀` to `e₀` when `f_* π₁(A, a₀) ⊆ p_* π₁(E, e₀)`.

* `IsCoveringMap.range_map_le_of_lift`: conversely, if `f` has a lift taking `a₀` to `e₀`, then
  `f_* π₁(A, a₀) ⊆ p_* π₁(E, e₀)`; this direction needs no assumption on `A`.
* `IsCoveringMap.exists_lift_iff_range_map_le`: the lifting criterion, a lift taking `a₀` to `e₀`
  exists if and only if `f_* π₁(A, a₀) ⊆ p_* π₁(E, e₀)`.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Section 1.3,
  Proposition 1.33 (pp. 61–62). Page numbers here are those of that edition.
-/

@[expose] public section

open Topology

variable {E X A : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace A]
  {p : E → X}

namespace IsCoveringMap

variable (hp : IsCoveringMap p)
include hp

open FundamentalGroup in
/-- **A map that lifts has its loops in the image of the cover.** Let $p : E \to X$ be a
covering map and $f : A \to X$ a continuous map with a continuous lift $\tilde f : A \to E$,
$p \circ \tilde f = f$, taking $a_0$ to a point $e_0$ over $f(a_0)$. Then
$f_*\pi_1(A, a_0) \subseteq p_*\pi_1(E, e_0)$ in $\pi_1(X, f(a_0))$. This is the "only if" part of
A. Hatcher, *Algebraic Topology* (online edition), Proposition 1.33, p. 61, there stated for
path-connected, locally path-connected $A$. -/
theorem range_map_le_of_lift {f : C(A, X)} {a₀ : A} {e₀ : E} (he : p e₀ = f a₀)
    {F : C(A, E)} (hF₀ : F a₀ = e₀) (hF : p ∘ F = f) :
    (map f a₀).range ≤ (mapOfEq ⟨p, hp.continuous⟩ he).range := by
  rintro _ ⟨γ, rfl⟩
  refine ⟨mapOfEq F hF₀ γ, ?_⟩
  rw [CategoryTheory.End.ext_iff, mapOfEq_apply, mapOfEq_apply, map_apply_asHom]
  simp only [Path.Homotopic.Quotient.map_cast]
  rw [Path.Homotopic.Quotient.cast_cast, ← Path.Homotopic.Quotient.map_comp]
  generalize γ.asHom = c
  induction c using Path.Homotopic.Quotient.ind with | mk c => ?_
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  congr 1
  ext t
  simp [← hF]

/-- **Lifting criterion.** Let $p : E \to X$ be a covering map, $f : A \to X$ a continuous map
from a path-connected, locally path-connected space $A$, and $e_0$ a point of $E$ with
$p(e_0) = f(a_0)$. Then $f$ has a continuous lift $\tilde f : A \to E$, $p \circ \tilde f = f$,
with $\tilde f(a_0) = e_0$ if and only if $f_*\pi_1(A, a_0) \subseteq p_*\pi_1(E, e_0)$ in
$\pi_1(X, f(a_0))$. A. Hatcher, *Algebraic Topology* (online edition), Proposition 1.33,
p. 61. -/
theorem exists_lift_iff_range_map_le [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    {f : C(A, X)} {a₀ : A} {e₀ : E} (he : p e₀ = f a₀) :
    (∃ F : C(A, E), F a₀ = e₀ ∧ p ∘ F = f) ↔
      (FundamentalGroup.map f a₀).range ≤
        (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he).range :=
  ⟨fun ⟨_, hF₀, hF⟩ ↦ hp.range_map_le_of_lift he hF₀ hF,
    fun h ↦ (hp.existsUnique_continuousMap_lifts_of_range_le he h).exists⟩

end IsCoveringMap
