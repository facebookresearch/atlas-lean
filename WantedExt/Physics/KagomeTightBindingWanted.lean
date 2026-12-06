/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Chemistry.VariationalPerturbationHuckel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-! # Kagome nearest-neighbour tight-binding model

The kagome lattice in the plane, its nearest-neighbour graph, and the one-particle operator
`-t` times its adjacency operator on `ℓ²` of the sites.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Physics

open scoped InnerProductSpace lp
open PhyslibExt.Chemistry.VariationalPerturbationHuckel

/-- The integer span `Λ = ℤ a₁ + ℤ a₂` of `a₁` and `a₂` in the plane. It is the triangular
Bravais lattice when `a₁` and `a₂` have equal length and enclose the angle `120°`. -/
def triangularLattice (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ m n : ℤ, x = m • a₁ + n • a₂}

/-- The union `Λ ∪ (Λ + a₁ / 2) ∪ (Λ - a₂ / 2)` of the integer span `Λ = triangularLattice a₁ a₂`
and two of its translates. When `a₁` and `a₂` have equal length and enclose the angle `120°`,
these are the sites of the kagome lattice. -/
noncomputable def kagomeSites (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  triangularLattice a₁ a₂ ∪ (fun x => x + (2⁻¹ : ℝ) • a₁) '' triangularLattice a₁ a₂ ∪
    (fun x => x - (2⁻¹ : ℝ) • a₂) '' triangularLattice a₁ a₂

/-- The graph on `kagomeSites a₁ a₂` joining distinct sites at distance `ℓ`. When `a₁` and `a₂`
have length `2ℓ` and enclose the angle `120°`, it is the nearest-neighbour graph of the kagome
lattice. -/
def kagomeGraph (ℓ : ℝ) (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) : SimpleGraph (kagomeSites a₁ a₂) :=
  SimpleGraph.fromRel fun u v => dist (u : EuclideanSpace ℝ (Fin 2)) v = ℓ

open Classical in
/-- **Kagome nearest-neighbour tight-binding model.** Let `a₁, a₂ ∈ ℝ²` have equal length
`2ℓ > 0` and enclose the angle `120°` (`2π / 3`), let `a₃ = -a₁ - a₂`, and let `Λ` be the
triangular lattice they span. The kagome lattice has the sites `Λ ∪ (Λ + a₁ / 2) ∪ (Λ - a₂ / 2)`
(`kagomeSites a₁ a₂`), two sites being nearest neighbours when their distance is `ℓ`
(`kagomeGraph ℓ a₁ a₂`). Then:

1. every site has exactly four nearest neighbours, and the bonds form corner-sharing triangles:
   each bond lies in exactly one triangle (its two ends have exactly one common neighbour), and
   each site lies in exactly two triangles;
2. for real hopping `t` there is a bounded self-adjoint operator `H` on `ℓ²` of the sites (one
   spin component; the spinful model acts in the same way on each spin) with
   `(H ψ)(v) = -t ∑_{u ∼ v} ψ(u)`;
3. on a finite set of sites, enumerated injectively by `f : Fin n → sites`, with the induced
   bonds, the matrix `⟪δ_{f i}, H δ_{f j}⟫` of `H` is the Hückel matrix `huckelMatrix 0 (-t)` of
   the induced graph, that is, `α = 0` and `β = -t`.

The sum over the neighbours is written as a `tsum`; by the first clause it is a sum of four
terms.

Sources: M. G. Yamada, T. Soejima, N. Tsuji, D. Hirai, M. Dincă and H. Aoki, *First-principles
design of a half-filled flat band of the kagome lattice in two-dimensional metal-organic
frameworks*, Phys. Rev. B 94, 081102(R) (2016), https://doi.org/10.1103/PhysRevB.94.081102,
arXiv:1510.00164v3, Eq. (1) with `t₁ = t`, `t₂ = 0`, and Fig. 1(c); D. L. Bergman, C. Wu and
L. Balents, *Band touching from real-space topology in frustrated hopping models*, Phys. Rev. B
78, 125104 (2008), https://doi.org/10.1103/PhysRevB.78.125104, arXiv:0803.3628v2, Eq. (1) and
Fig. 1. -/
public theorem_wanted kagome_tightBinding {ℓ : ℝ} (hℓ : 0 < ℓ)
    {a₁ a₂ : EuclideanSpace ℝ (Fin 2)} (ha₁ : ‖a₁‖ = 2 * ℓ) (ha₂ : ‖a₂‖ = 2 * ℓ)
    (hangle : InnerProductGeometry.angle a₁ a₂ = 2 * Real.pi / 3) (t : ℝ) :
    let G := kagomeGraph ℓ a₁ a₂
    ((∀ v, (G.neighborSet v).encard = 4) ∧
      (∀ u v, G.Adj u v → ∃! w, G.Adj u w ∧ G.Adj v w) ∧
      ∀ v, {s : Finset (kagomeSites a₁ a₂) | v ∈ s ∧ G.IsNClique 3 s}.encard = 2) ∧
    ∃ H : ℓ²(kagomeSites a₁ a₂, ℂ) →L[ℂ] ℓ²(kagomeSites a₁ a₂, ℂ), IsSelfAdjoint H ∧
      (∀ (ψ : ℓ²(kagomeSites a₁ a₂, ℂ)) (v : kagomeSites a₁ a₂),
        H ψ v = -(t : ℂ) * ∑' u : G.neighborSet v, ψ (u : kagomeSites a₁ a₂)) ∧
      ∀ (n : ℕ) (f : Fin n → kagomeSites a₁ a₂), Function.Injective f →
        ∀ (i j : Fin n),
          ⟪lp.single 2 (f i) (1 : ℂ), H (lp.single 2 (f j) (1 : ℂ))⟫_ℂ =
            ((huckelMatrix 0 (-t) (G.comap f) i j : ℝ) : ℂ)

end WantedExt.Physics
