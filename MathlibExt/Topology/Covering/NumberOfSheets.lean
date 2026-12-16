/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.LocallyConstant.Basic
public import MathlibExt.Topology.Covering.DeckTransformations

/-!
# The number of sheets of a covering space

Let `p : E → X` be a covering map. The cardinality of the fiber `p ⁻¹' {x}` is the number of
sheets of `p` over `x`.

* `IsCoveringMap.isLocallyConstant_cardinalMk_fiber`: the cardinality of the fiber over `x` is a
  locally constant function of `x`.
* `IsCoveringMap.cardinalMk_fiber_eq`: if `X` is preconnected, all fibers have the same
  cardinality.
* `IsCoveringMap.quotientRangeEquivFiber` (with `quotientRangeEquivFiber_mk`): if `E` is
  path-connected and `e` lies over `x`, the cosets of the image subgroup `p_* π₁(E, e)` in
  `π₁(X, x)` are in bijection with the fiber over `x`, a coset being sent to the monodromy at `e`
  of any of its loop classes.
* `IsCoveringMap.lift_cardinalMk_fiber_eq_lift_cardinalMk_quotient` and
  `IsCoveringMap.natCard_fiber_eq_index`: hence the number of sheets over `x` is the index of
  `p_* π₁(E, e)` in `π₁(X, x)`, as a cardinal and as a natural number.

The bijection is the stabilizer description of the monodromy action of `π₁(X, x)` on the fiber:
the stabilizer of `e` is `p_* π₁(E, e)` (`IsCoveringMap.mem_range_mapOfEq_iff_monodromy_eq`), and
the action is transitive when `E` is path-connected (`IsCoveringMap.exists_monodromy_eq`).

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Section 1.3, p. 56
  and Proposition 1.32 (p. 61). Page numbers here are those of that edition.
-/

@[expose] public section

open Function Topology

universe u v

variable {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

namespace IsCoveringMap

variable (hp : IsCoveringMap p)
include hp

/-- **The number of sheets of a covering map is locally constant.** For a covering map
$p : E \to X$, the cardinality of the fiber $p^{-1}(x)$ is a locally constant function of
$x \in X$. Stated in A. Hatcher, *Algebraic Topology* (online edition), Section 1.3, p. 56. -/
theorem isLocallyConstant_cardinalMk_fiber :
    IsLocallyConstant fun x : X ↦ Cardinal.mk (p ⁻¹' {x}) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  obtain ⟨hd, U, hxU, hU, hpU, H, hH⟩ := hp x
  filter_upwards [hU.mem_nhds hxU] with y hy
  exact (Cardinal.mk_congr (IsEvenlyCovered.fiberHomeomorph
    (⟨hd, U, hy, hU, hpU, H, hH⟩ : IsEvenlyCovered p y (p ⁻¹' {x}))).toEquiv).symm

/-- **A covering map of a preconnected space has a constant number of sheets.** For a covering map
$p : E \to X$ with $X$ preconnected, any two fibers $p^{-1}(x)$ and $p^{-1}(y)$ have the same
cardinality. Stated in A. Hatcher, *Algebraic Topology* (online edition), Section 1.3, p. 56,
for connected $X$. -/
theorem cardinalMk_fiber_eq [PreconnectedSpace X] (x y : X) :
    Cardinal.mk (p ⁻¹' {x}) = Cardinal.mk (p ⁻¹' {y}) :=
  hp.isLocallyConstant_cardinalMk_fiber.apply_eq_of_preconnectedSpace x y

/-- **The cosets of $p_*\pi_1(E, e)$ correspond to the points of the fiber.** Let $p : E \to X$
be a covering map with $E$ path-connected, and let $e$ be a point of $E$ over $x \in X$. Write
$H = p_*\pi_1(E, e)$, a subgroup of $\pi_1(X, x)$, where the product $\gamma\delta$ of two loop
classes traverses $\delta$ first. Sending the coset $\gamma H$ to the endpoint of the lift of
$\gamma$ starting at $e$ is a well-defined bijection from the cosets of $H$ onto the fiber
$p^{-1}(x)$. This is the bijection constructed in the proof of A. Hatcher, *Algebraic Topology*
(online edition), Proposition 1.32, p. 61. -/
noncomputable def quotientRangeEquivFiber [PathConnectedSpace E] {x : X} (e : p ⁻¹' {x}) :
    FundamentalGroup X x ⧸ (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range ≃
      p ⁻¹' {x} :=
  letI := hp.fundamentalGroupMulAction x
  have hstab : (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range =
      MulAction.stabilizer (FundamentalGroup X x) e := by
    ext γ
    exact hp.mem_range_mapOfEq_iff_monodromy_eq e γ
  (Subgroup.quotientEquivOfEq hstab).trans <|
    Equiv.ofBijective (MulAction.ofQuotientStabilizer _ e)
      ⟨MulAction.injective_ofQuotientStabilizer _ e, fun e' ↦ by
        obtain ⟨γ, hγ⟩ := hp.exists_monodromy_eq e e'
        exact ⟨QuotientGroup.mk (FundamentalGroup.fromPath γ), hγ⟩⟩

/-- **The fiber point of a coset is the endpoint of a lift.** Let $p : E \to X$ be a covering map
with $E$ path-connected, $e$ a point of $E$ over $x$ and $\gamma \in \pi_1(X, x)$. The bijection
from the cosets of $p_*\pi_1(E, e)$ onto the fiber $p^{-1}(x)$ sends the coset of $\gamma$ to the
endpoint of the lift of $\gamma$ starting at $e$. A. Hatcher, *Algebraic Topology* (online
edition), proof of Proposition 1.32, p. 61. -/
theorem quotientRangeEquivFiber_mk [PathConnectedSpace E] {x : X} (e : p ⁻¹' {x})
    (γ : FundamentalGroup X x) :
    hp.quotientRangeEquivFiber e (QuotientGroup.mk γ) = hp.monodromy γ.asHom e :=
  rfl

/-- **The number of sheets is the index of $p_*\pi_1(E, e)$.** Let $p : E \to X$ be a covering
map with $E$ path-connected, and let $e$ be a point of $E$ over $x \in X$. Then the cardinality
of the fiber $p^{-1}(x)$ equals the index of the subgroup $p_*\pi_1(E, e)$ in $\pi_1(X, x)$, that
is, the cardinality of its set of cosets. A. Hatcher, *Algebraic Topology* (online edition),
Proposition 1.32, p. 61, states this for a covering space with $X$ and $E$ both path-connected. -/
theorem lift_cardinalMk_fiber_eq_lift_cardinalMk_quotient [PathConnectedSpace E] {x : X}
    (e : p ⁻¹' {x}) :
    Cardinal.lift.{v} (Cardinal.mk (p ⁻¹' {x})) =
      Cardinal.lift.{u} (Cardinal.mk
        (FundamentalGroup X x ⧸ (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range)) :=
  Cardinal.lift_mk_eq'.2 ⟨(hp.quotientRangeEquivFiber e).symm⟩

/-- **A finite number of sheets is the index of $p_*\pi_1(E, e)$.** Let $p : E \to X$ be a
covering map with $E$ path-connected, and let $e$ be a point of $E$ over $x \in X$. The number of
points of the fiber $p^{-1}(x)$ equals the index of $p_*\pi_1(E, e)$ in $\pi_1(X, x)$, where an
infinite fiber and an infinite index both count as $0$. A. Hatcher, *Algebraic Topology*
(online edition), Proposition 1.32, p. 61, states this for a covering space with $X$ and $E$ both
path-connected. -/
theorem natCard_fiber_eq_index [PathConnectedSpace E] {x : X} (e : p ⁻¹' {x}) :
    Nat.card (p ⁻¹' {x}) = (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range.index := by
  rw [Subgroup.index_eq_card]
  exact (Nat.card_congr (hp.quotientRangeEquivFiber e)).symm

end IsCoveringMap
