/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Domains.Chemistry.BenzenoidsFullerenes.BenzenoidFullereneModels

/-!
# Thurston's asymptotic fullerene growth theorem

Fullerenes correspond to lattice points of positive area for a Hermitian form of signature
`(1, 9)` on `ℂ^10`, modulo a lattice group, with area proportional to the number of vertices;
hence the number of fullerenes with at most `n` vertices grows like `n^10`.

## Scope of the formalization

Fullerenes are counted up to graph isomorphism; by Whitney's theorem this is isomorphism of
plane graphs with mirror images identified, which changes counts by a factor of at most `2`, as
the source allows. Only Part 3 of the theorem, the `Θ(n^10)` growth of the number of fullerenes
with at most `n` vertices, is stated. Parts 1 and 2 (the complex hyperbolic orbifold structure
`ℂH⁹/Γ` of the moduli space of flat cone metrics, and the correspondence between fullerenes and
`Γ`-orbits of positive-area Eisenstein lattice points off the collision hyperplanes) are omitted
pending complex-hyperbolic prerequisites.

Source: W. P. Thurston, *Shapes of polyhedra and triangulations of the sphere*, Geometry and
Topology Monographs 1 (1998), 511–549, https://doi.org/10.2140/gtm.1998.1.511.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Chemistry.BenzenoidsFullerenes

open Domains.Chemistry.BenzenoidsFullerenes

/-- A graph on `Fin n` is a fullerene graph when it is the graph of some fullerene structure
(the faces are then determined by Whitney's theorem). -/
def IsFullereneGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ F : FullereneGraph (Fin n), F.graph = G

/-- The isomorphism classes of fullerene graphs with `n` vertices. -/
def FullereneIsoClass (n : ℕ) : Type :=
  Quot fun G H : {G : SimpleGraph (Fin n) // IsFullereneGraph G} => Nonempty (G.1 ≃g H.1)

/-- The number `N(n)` of isomorphism classes of fullerenes with at most `n` vertices.

Source: W. P. Thurston, Geometry and Topology Monographs 1 (1998), 511–549,
https://doi.org/10.2140/gtm.1998.1.511. -/
noncomputable def fullereneCountUpTo (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (n + 1), Nat.card (FullereneIsoClass m)

/-- Thurston, part 3: there are constants `0 < c ≤ C` with `c n^10 ≤ N(n) ≤ C n^10` for all
`n ≥ 20`, where `N(n)` is the number of isomorphism classes of fullerenes with at most `n`
vertices.

Source: W. P. Thurston, Geometry and Topology Monographs 1 (1998), 511–549,
https://doi.org/10.2140/gtm.1998.1.511. -/
public theorem_wanted thurston_fullerene_count :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n : ℕ, 20 ≤ n →
      c * (n : ℝ) ^ 10 ≤ (fullereneCountUpTo n : ℝ) ∧ (fullereneCountUpTo n : ℝ) ≤ C * (n : ℝ) ^ 10

end WantedExt.Chemistry.BenzenoidsFullerenes
