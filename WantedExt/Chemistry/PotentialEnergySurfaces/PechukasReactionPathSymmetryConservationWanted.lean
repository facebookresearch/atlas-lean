/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Domains.Chemistry.PotentialEnergySurfaces.PESModels

/-! # Pechukas symmetry-conservation theorem for steepest-descent reaction paths -/

@[expose] public section

open Domains.Chemistry.PotentialEnergySurfaces

namespace WantedExt.Chemistry.PotentialEnergySurfaces

open Filter Topology

/-- Part 1 (conservation of symmetry along steepest descent). Let a finite group `G` act on
mass-weighted coordinates `ℝ^m` by linear isometries (orthogonal maps: the action is additive,
commutes with real scalars and is isometric), let `U ⊆ ℝ^m` be open and `G`-invariant, and let
`V` be of class `C²` on `U` with `V (g • x) = V x`. If `x` solves `x' = -∇V(x)` in `U` on an open
interval `I ∋ 0`, then the stabilizer `G_{x(t)} = {g | g • x(t) = x(t)}` equals `G_{x(0)}` for
every `t ∈ I`. If moreover `[0, ∞) ⊆ I` and `x(t) → x∞ ∈ U` as `t → ∞`, then `x∞` is a critical
point and `G_{x(0)} ⊆ G_{x∞}` (the inclusion may be strict). The conservation statement is
stated for every solution on an open interval; maximal solutions are a special case.

Sources: Philip Pechukas, *On simple saddle points of a potential surface, the conservation of
nuclear symmetry along paths of steepest descent, and the symmetry of transition states*, The
Journal of Chemical Physics 64 (1976) 1516–1521, <https://doi.org/10.1063/1.432370>. -/
public theorem_wanted pechukas_stabilizer_conserved {m : ℕ} {G : Type*} [Group G] [Finite G]
    [DistribMulAction G (EuclideanSpace ℝ (Fin m))]
    [SMulCommClass ℝ G (EuclideanSpace ℝ (Fin m))]
    [IsIsometricSMul G (EuclideanSpace ℝ (Fin m))]
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU : IsOpen U) (hUG : ∀ g : G, ∀ y ∈ U, g • y ∈ U)
    (V : EuclideanSpace ℝ (Fin m) → ℝ) (hV : ContDiffOn ℝ 2 V U)
    (hVG : ∀ g : G, ∀ y ∈ U, V (g • y) = V y)
    (x : ℝ → EuclideanSpace ℝ (Fin m)) (I : Set ℝ) (hIo : IsOpen I) (hIc : IsPreconnected I)
    (h0 : (0 : ℝ) ∈ I) (hx : IsSteepestDescentOn V U I x) :
    (∀ t ∈ I, MulAction.stabilizer G (x t) = MulAction.stabilizer G (x 0)) ∧
      ∀ xinf : EuclideanSpace ℝ (Fin m), Set.Ici (0 : ℝ) ⊆ I → Tendsto x atTop (𝓝 xinf) →
        xinf ∈ U → gradient V xinf = 0 ∧
          MulAction.stabilizer G (x 0) ≤ MulAction.stabilizer G xinf

/-- Part 2 (branches from a transition state). In the setting of
`pechukas_stabilizer_conserved`, let `xstar ∈ U` be a transition state (nondegenerate critical
point of index `1`) and `v` a unit eigenvector of the negative eigenvalue of `∇²V(xstar)`. Then
there is a homomorphism `χ : G_{xstar} → {±1}` with `g • v = χ(g) v`, and:
* the unstable set of `xstar` is `xstar` together with the two disjoint branches leaving along
  `+v` and `-v`, each of which is a single steepest-descent trajectory, defined on an open
  half-line `(-∞, b)` or on all of `ℝ`;
* near `xstar` the unstable set is a `C¹` curve through `xstar` tangent to `v`;
* each `g ∈ G_{xstar}` maps the `+v` branch onto the `χ(g) v` branch;
* every point `x ≠ xstar` of either branch has stabilizer `G_x = ker χ`.

Sources: Philip Pechukas, *On simple saddle points of a potential surface, the conservation of
nuclear symmetry along paths of steepest descent, and the symmetry of transition states*, The
Journal of Chemical Physics 64 (1976) 1516–1521, <https://doi.org/10.1063/1.432370>. -/
public theorem_wanted pechukas_transitionState_branches {m : ℕ} {G : Type*} [Group G]
    [Finite G] [DistribMulAction G (EuclideanSpace ℝ (Fin m))]
    [SMulCommClass ℝ G (EuclideanSpace ℝ (Fin m))]
    [IsIsometricSMul G (EuclideanSpace ℝ (Fin m))]
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU : IsOpen U) (hUG : ∀ g : G, ∀ y ∈ U, g • y ∈ U)
    (V : EuclideanSpace ℝ (Fin m) → ℝ) (hV : ContDiffOn ℝ 2 V U)
    (hVG : ∀ g : G, ∀ y ∈ U, V (g • y) = V y)
    (xstar v : EuclideanSpace ℝ (Fin m)) (hxU : xstar ∈ U) (hts : IsTransitionState V xstar)
    (hv : IsTransitionVector V xstar v) :
    ∃ χ : MulAction.stabilizer G xstar →* ℤˣ,
      (∀ g : MulAction.stabilizer G xstar, (g : G) • v = ((χ g : ℤ) : ℝ) • v) ∧
      unstableSet V U xstar =
        insert xstar (descentBranch V U xstar v ∪ descentBranch V U xstar (-v)) ∧
      Disjoint (descentBranch V U xstar v) (descentBranch V U xstar (-v)) ∧
      xstar ∉ descentBranch V U xstar v ∪ descentBranch V U xstar (-v) ∧
      (∀ w ∈ ({v, -v} : Set (EuclideanSpace ℝ (Fin m))),
        ∃ (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin m)), IsOpen I ∧ IsPreconnected I ∧
          I.Nonempty ∧ (∀ t ∈ I, ∀ s ≤ t, s ∈ I) ∧ IsSteepestDescentOn V U I γ ∧
          descentBranch V U xstar w = γ '' I) ∧
      (∃ c : ℝ → EuclideanSpace ℝ (Fin m), ContDiff ℝ 1 c ∧ c 0 = xstar ∧ HasDerivAt c v 0 ∧
        ∃ δ : ℝ, 0 < δ ∧ ∃ ε : ℝ, 0 < ε ∧
          Metric.ball xstar ε ∩ unstableSet V U xstar =
            Metric.ball xstar ε ∩ c '' Set.Ioo (-δ) δ) ∧
      (∀ g : MulAction.stabilizer G xstar,
        (fun y => (g : G) • y) '' descentBranch V U xstar v =
          descentBranch V U xstar (((χ g : ℤ) : ℝ) • v)) ∧
      ∀ x ∈ descentBranch V U xstar v ∪ descentBranch V U xstar (-v),
        MulAction.stabilizer G x = χ.ker.map (MulAction.stabilizer G xstar).subtype

end WantedExt.Chemistry.PotentialEnergySurfaces
