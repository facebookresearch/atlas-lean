/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import PhyslibExt.Chemistry.VariationalPerturbationHuckel

/-! # The honeycomb nearest-neighbour tight-binding model

The one-particle operator `-t` times the adjacency operator of the honeycomb lattice in the plane,
with two sites per unit cell and real hopping energy `t`, on the complex Hilbert space of
square-summable wave functions on the sites. It is bounded with norm at most `3 |t|` and
self-adjoint, and its compressions to finite sets of sites are Hückel matrices with `α = 0` and
`β = -t`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Physics

open PhyslibExt.Chemistry.VariationalPerturbationHuckel
open scoped lp InnerProductSpace

/-- The triangular Bravais lattice `Λ = {m a₁ + n a₂ | m n : ℤ}` of the honeycomb lattice with
nearest-neighbour distance `a`, spanned by `a₁ = (a / 2) (3, √3)` and `a₂ = (a / 2) (3, -√3)`. -/
noncomputable def honeycombBravais (a : ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ m n : ℤ, x = (m : ℝ) • ((a / 2) • ((3 : ℝ), √3)) + (n : ℝ) • ((a / 2) • ((3 : ℝ), -√3))}

/-- The nearest-neighbour vectors `δ₁ = (a / 2) (1, √3)`, `δ₂ = (a / 2) (1, -√3)` and
`δ₃ = -a (1, 0)` of the honeycomb lattice, indexed by `0`, `1`, `2`. -/
noncomputable def honeycombBond (a : ℝ) : Fin 3 → ℝ × ℝ :=
  ![(a / 2) • ((1 : ℝ), √3), (a / 2) • ((1 : ℝ), -√3), -a • ((1 : ℝ), 0)]

/-- The sites `A ∪ B` of the honeycomb lattice, with sublattices `A = Λ` and `B = Λ + δ₃`. -/
noncomputable def honeycombSites (a : ℝ) : Set (ℝ × ℝ) :=
  honeycombBravais a ∪ (· + honeycombBond a 2) '' honeycombBravais a

/-- The nearest-neighbour bonds of the honeycomb lattice: each `A` site `R` is joined to the
three `B` sites `R + δⱼ`, and the relation is symmetrised. -/
noncomputable def honeycombGraph (a : ℝ) : SimpleGraph (honeycombSites a) :=
  SimpleGraph.fromRel fun u v =>
    (u : ℝ × ℝ) ∈ honeycombBravais a ∧ ∃ j, (v : ℝ × ℝ) = (u : ℝ × ℝ) + honeycombBond a j

/-- **The honeycomb nearest-neighbour tight-binding model.** Let `a > 0`, let `Λ` be the
triangular lattice spanned by `a₁ = (a / 2) (3, √3)` and `a₂ = (a / 2) (3, -√3)`
(`honeycombBravais`), let `δ₁ = (a / 2) (1, √3)`, `δ₂ = (a / 2) (1, -√3)`, `δ₃ = -a (1, 0)`
(`honeycombBond`), and let the honeycomb lattice have sites `A ∪ B` with `A = Λ` and
`B = Λ + δ₃` (`honeycombSites`), each `A` site `R` being joined to the three `B` sites `R + δⱼ`
(`honeycombGraph`). Then every site has exactly three nearest neighbours, and for every real
hopping energy `t` there is a bounded operator `H` on `ℓ²(A ∪ B; ℂ)` with
`(H ψ)(v) = -t ∑_{u ∼ v} ψ(u)`, the sum running over the three nearest neighbours `u` of `v`,
such that `‖H‖ ≤ 3 |t|`, `H` is self-adjoint, and for every finite family of distinct sites
`e : Fin n ↪ A ∪ B` the matrix `⟪δ_{e i}, H δ_{e j}⟫` of the compression of `H` to their span is
the Hückel matrix `huckelMatrix 0 (-t) G` of the induced graph `G` on those sites, that is
`α = 0` and `β = -t`. The formula determines `H`, which is the nearest-neighbour model for one
spin.

Source: A. H. Castro Neto, F. Guinea, N. M. R. Peres, K. S. Novoselov and A. K. Geim, *The
electronic properties of graphene*, Reviews of Modern Physics 81 (2009), 109–162,
doi:10.1103/RevModPhys.81.109, Eqs. (1)–(5) of arXiv:0709.1163v2 with `t' = 0`, and Fig. 2.
The description of graphene analogues follows D. Sheberla et al., *High electrical conductivity in
Ni₃(2,3,6,7,10,11-hexaiminotriphenylene)₂, a semiconducting metal–organic graphene analogue*,
Journal of the American Chemical Society 136 (2014), doi:10.1021/ja502765n. -/
public theorem_wanted honeycomb_tightBinding {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (∀ v : honeycombSites a, ((honeycombGraph a).neighborSet v).ncard = 3) ∧
    ∃ H : ℓ²(honeycombSites a, ℂ) →L[ℂ] ℓ²(honeycombSites a, ℂ),
      (∀ (ψ : ℓ²(honeycombSites a, ℂ)) (v : honeycombSites a),
        H ψ v = -(t : ℂ) * ∑' u : (honeycombGraph a).neighborSet v, ψ u) ∧
      ‖H‖ ≤ 3 * |t| ∧ IsSelfAdjoint H ∧
      ∀ (n : ℕ) (e : Fin n ↪ honeycombSites a) (i j : Fin n),
        haveI := Classical.decRel ((honeycombGraph a).comap e).Adj
        ⟪lp.single 2 (e i) (1 : ℂ), H (lp.single 2 (e j) 1)⟫_ℂ =
          (huckelMatrix 0 (-t) ((honeycombGraph a).comap e) i j : ℂ)

end WantedExt.Physics
