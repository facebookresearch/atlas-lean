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
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Domains.Chemistry.PotentialEnergySurfaces.PESModels

/-! # McIver–Stanton symmetry rules for chemical transition states -/

@[expose] public section

open Domains.Chemistry.PotentialEnergySurfaces

namespace WantedExt.Chemistry.PotentialEnergySurfaces

open Filter Topology

/-- McIver–Stanton symmetry rules. Let a finite group `G` act on mass-weighted nuclear
coordinates `ℝ^m` by linear isometries (orthogonal maps: rotations, reflections and permutations
of identical nuclei), let `U ⊆ ℝ^m` be open and `G`-invariant, and let `V` be of class `C²` on
`U` with `V (g • x) = V x`. Let `xstar ∈ U` be a transition state (nondegenerate critical point
of index `1`) with stabilizer `G_{xstar}`, and `v` a transition vector (unit eigenvector of the
negative eigenvalue of `∇²V(xstar)`). Let `γ₊`, `γ₋` be the steepest-descent branches
(`x' = -∇V(x)`, defined for all times) leaving `xstar` along `+v` and `-v`, converging to the
critical points `x₊, x₋ ∈ U` as `t → ∞`. Then there is a homomorphism
`χ : G_{xstar} → {±1}` such that:
1. `g • v = χ(g) v` for `g ∈ G_{xstar}`, so `v` spans a real one-dimensional representation;
2. `χ(g) = 1` iff `g` maps each branch (as a set) to itself, and then `g` fixes both branches
   pointwise and fixes `x₊` and `x₋`; `χ(g) = -1` iff `g` exchanges the branches, and then
   `g • x₊ = x₋`;
3. `ker χ ⊆ G_{x₊} ∩ G_{x₋}` and `[G_{xstar} : ker χ] ≤ 2`; if moreover `x₊ ≠ x₋`, then `χ` is
   nontrivial iff some `g ∈ G_{xstar}` maps `x₊` to `x₋`, in which case the index is `2`, and
   otherwise `χ` is trivial, i.e. `G_{xstar} = ker χ ⊆ G_{x₊} ∩ G_{x₋}`.
The hypothesis `x₊ ≠ x₋` cannot be dropped (a tilted Mexican-hat surface with trivial `G` has
both branches descending to one minimum).

Sources: Richard E. Stanton and James W. McIver, *Group theoretical selection rules for the
transition states of chemical reactions*, Journal of the American Chemical Society 97 (1975)
3632–3646, <https://doi.org/10.1021/ja00846a012>. -/
public theorem_wanted mciverStanton_symmetry_rules {m : ℕ} {G : Type*} [Group G] [Finite G]
    [DistribMulAction G (EuclideanSpace ℝ (Fin m))]
    [SMulCommClass ℝ G (EuclideanSpace ℝ (Fin m))]
    [IsIsometricSMul G (EuclideanSpace ℝ (Fin m))]
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU : IsOpen U) (hUG : ∀ g : G, ∀ y ∈ U, g • y ∈ U)
    (V : EuclideanSpace ℝ (Fin m) → ℝ) (hV : ContDiffOn ℝ 2 V U)
    (hVG : ∀ g : G, ∀ y ∈ U, V (g • y) = V y)
    (xstar v xp xm : EuclideanSpace ℝ (Fin m)) (hxU : xstar ∈ U)
    (hts : IsTransitionState V xstar) (hv : IsTransitionVector V xstar v)
    (γp γm : ℝ → EuclideanSpace ℝ (Fin m))
    (hγp : IsSteepestDescentOn V U Set.univ γp) (hγp' : LeavesAlong xstar v Set.univ γp)
    (hγpl : Tendsto γp atTop (𝓝 xp)) (hxpU : xp ∈ U) (hxpc : gradient V xp = 0)
    (hγm : IsSteepestDescentOn V U Set.univ γm) (hγm' : LeavesAlong xstar (-v) Set.univ γm)
    (hγml : Tendsto γm atTop (𝓝 xm)) (hxmU : xm ∈ U) (hxmc : gradient V xm = 0) :
    ∃ χ : MulAction.stabilizer G xstar →* ℤˣ,
      (∀ g : MulAction.stabilizer G xstar, (g : G) • v = ((χ g : ℤ) : ℝ) • v) ∧
      (∀ g : MulAction.stabilizer G xstar,
        (χ g = 1 ↔ (fun y => (g : G) • y) '' Set.range γp = Set.range γp ∧
          (fun y => (g : G) • y) '' Set.range γm = Set.range γm) ∧
        (χ g = 1 → (∀ t, (g : G) • γp t = γp t) ∧ (∀ t, (g : G) • γm t = γm t) ∧
          (g : G) • xp = xp ∧ (g : G) • xm = xm) ∧
        (χ g = -1 ↔ (fun y => (g : G) • y) '' Set.range γp = Set.range γm ∧
          (fun y => (g : G) • y) '' Set.range γm = Set.range γp) ∧
        (χ g = -1 → (g : G) • xp = xm)) ∧
      (∀ g : MulAction.stabilizer G xstar, χ g = 1 → (g : G) • xp = xp ∧ (g : G) • xm = xm) ∧
      χ.ker.index ≤ 2 ∧
      (xp ≠ xm →
        ((∃ g : MulAction.stabilizer G xstar, χ g ≠ 1) ↔
          ∃ g : MulAction.stabilizer G xstar, (g : G) • xp = xm) ∧
        ((∃ g : MulAction.stabilizer G xstar, (g : G) • xp = xm) → χ.ker.index = 2) ∧
        ((¬ ∃ g : MulAction.stabilizer G xstar, (g : G) • xp = xm) →
          ∀ g : MulAction.stabilizer G xstar, χ g = 1))

/-- Corollary of the McIver–Stanton rules. In the symmetric setting of
`mciverStanton_symmetry_rules`, let `x ∈ U` be a nondegenerate critical point and `W` a subspace
of the sum of the negative eigenspaces of the Hessian operator `∇²V(x)` that is invariant and
irreducible under the stabilizer `G_x` and has dimension at least `2` (a degenerate irreducible
representation carried by negative eigenvalues). Then the Morse index of `x` is at least `2`, so
`x` is not a transition state.

Sources: Richard E. Stanton and James W. McIver, *Group theoretical selection rules for the
transition states of chemical reactions*, Journal of the American Chemical Society 97 (1975)
3632–3646, <https://doi.org/10.1021/ja00846a012>. -/
public theorem_wanted not_isTransitionState_of_degenerate_negative_irrep {m : ℕ} {G : Type*}
    [Group G] [Finite G] [DistribMulAction G (EuclideanSpace ℝ (Fin m))]
    [SMulCommClass ℝ G (EuclideanSpace ℝ (Fin m))]
    [IsIsometricSMul G (EuclideanSpace ℝ (Fin m))]
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU : IsOpen U) (hUG : ∀ g : G, ∀ y ∈ U, g • y ∈ U)
    (V : EuclideanSpace ℝ (Fin m) → ℝ) (hV : ContDiffOn ℝ 2 V U)
    (hVG : ∀ g : G, ∀ y ∈ U, V (g • y) = V y)
    (x : EuclideanSpace ℝ (Fin m)) (hxU : x ∈ U) (hcrit : IsNondegenerateCriticalPoint V x)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    (hWneg : W ≤ ⨆ (μ : ℝ) (_ : μ < 0), Module.End.eigenspace
      (hessian V x : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) μ)
    (hWinv : ∀ g ∈ MulAction.stabilizer G x, ∀ w ∈ W, g • w ∈ W)
    (hWirr : ∀ W' : Submodule ℝ (EuclideanSpace ℝ (Fin m)), W' ≤ W →
      (∀ g ∈ MulAction.stabilizer G x, ∀ w ∈ W', g • w ∈ W') → W' = ⊥ ∨ W' = W)
    (hWdim : 2 ≤ Module.finrank ℝ W) :
    2 ≤ morseIndex (hessian V x) ∧ ¬ IsTransitionState V x

end WantedExt.Chemistry.PotentialEnergySurfaces
