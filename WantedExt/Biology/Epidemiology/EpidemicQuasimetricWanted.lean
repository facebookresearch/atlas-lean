/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.EpidemicQuasimetric
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# An effective-resistance lower bound for the epidemic quasimetric

For a finite connected graph `G`, Ericson, Poggi-Corradini and Zhang compare the epidemic
quasimetric `ε` (`Domains.Biology.Epidemiology.EpidemicQuasimetric.epidemicDist`) with the
effective resistance `R_eff` (`SimpleGraph.effectiveResistance`). The statements below are:

* `conductance_eq_capacity_eq_modulus`: `C_eff = cap = Mod`;
* `effectiveResistance_metric`: `R_eff` is a metric on the vertices;
* `epidemicDist_pos`, `exists_epidemicDist_triangle_failure`: `ε` is positive for distinct
  vertices, and its triangle inequality can fail by an arbitrarily large factor;
* `dist_sq_mul_modulus_le_epidemicDist`, `dist_sq_div_effectiveResistance_le_epidemicDist`: the
  bounds `d_G(a, b)² Mod(a, b) ≤ ε(a, b)` and `ε(a, b) ≥ d_G(a, b)² / R_eff(a, b)`;
* `one_le_discrepancy`: the discrepancy `δ = R_eff ε / d_G²` is at least `1`;
* `discrepancy_pathGraph`, `discrepancy_star_hub`, `discrepancy_star_leaves`,
  `discrepancy_complete`, `discrepancy_completeWithPendant`: the discrepancy is between `2` and `4`
  on paths, `m + 1` and `m` on the star with `m` leaves, `2 (N - 1)` on the complete graph on `N`
  vertices, and `N (N - 1) / 2 + 2` between the pendant vertex and its neighbour in the complete
  graph on `N` vertices with a pendant vertex (Examples 7.1 and 7.2: linear and quadratic growth).

The symmetry of `ε` is `epidemicDist_comm`, proved in the `Domains` module.

For the complete graph the source writes `δ = (N - 1) / 2`; with its own values `R_eff = 2 / N` and
`ε = N (N - 1)` (and `d_G = 1`) the definition `δ = R_eff ε / d_G²` gives `2 (N - 1)`, which is the
statement here. The source's claim that `δ` grows linearly with `N` holds either way.

## References

* J. Ericson, P. Poggi-Corradini and H. Zhang, *Effective resistance on graphs and the Epidemic
  quasimetric*, Involve 7 (2014) 97–124, doi:10.2140/involve.2014.7.97 (arXiv:1210.1460):
  Sections 3 to 7.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.EpidemicQuasimetricWanted

open Domains.Biology.Epidemiology.EpidemicQuasimetric

/-- **Effective conductance, capacity and modulus coincide** (Ericson, Poggi-Corradini and Zhang,
Theorem 6.3). In a finite connected graph, for distinct vertices
`a` and `b`, the effective conductance `1 / R_eff(a, b)` equals the capacity and the modulus of
the family of paths from `a` to `b`.

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 6 (doi:10.2140/involve.2014.7.97,
arXiv:1210.1460). -/
theorem_wanted conductance_eq_capacity_eq_modulus {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) {a b : V} (hab : a ≠ b) :
    G.effectiveConductance a b = G.capacity a b ∧ G.capacity a b = G.modulus a b

/-- **Effective resistance is a metric** (Ericson, Poggi-Corradini and Zhang, Proposition 5.7). In
a finite connected graph, `R_eff` vanishes exactly on the diagonal, is symmetric and satisfies
the triangle inequality.

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 5 (doi:10.2140/involve.2014.7.97,
arXiv:1210.1460). -/
theorem_wanted effectiveResistance_metric {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    (∀ a, G.effectiveResistance a a = 0) ∧
      (∀ a b, G.effectiveResistance a b = 0 → a = b) ∧
      (∀ a b, G.effectiveResistance a b = G.effectiveResistance b a) ∧
      ∀ a b c, G.effectiveResistance a c ≤ G.effectiveResistance a b + G.effectiveResistance b c

/-- **The epidemic quasimetric is positive.** In a finite connected graph, `ε(x, y) > 0` for
distinct vertices `x` and `y`.

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 3 (doi:10.2140/involve.2014.7.97,
arXiv:1210.1460). -/
theorem_wanted epidemicDist_pos {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) {x y : V} (hxy : x ≠ y) :
    0 < epidemicDist G x y

open scoped Classical in
/-- **The triangle inequality fails by an arbitrarily large factor.** For every real `M` there
are a finite connected graph and three vertices with `ε(x, z) > M (ε(x, y) + ε(y, z))`.

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 3, Example 3.1
(doi:10.2140/involve.2014.7.97, arXiv:1210.1460), where `ε(x₁, x₂) = 3`, `ε(x₂, x₃) = 4` and
`ε(x₁, x₃) = N + 5` for a graph depending on `N`. -/
theorem_wanted exists_epidemicDist_triangle_failure (M : ℝ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (x y z : Fin n), G.Connected ∧
      M * ((epidemicDist G x y + epidemicDist G y z : ℕ) : ℝ) < epidemicDist G x z

/-- **The modulus bound** (Ericson, Poggi-Corradini and Zhang, Proposition 6.4):
`d_G(a, b)² Mod(a, b) ≤ ε(a, b)` for distinct vertices of a finite connected graph.

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 6 (doi:10.2140/involve.2014.7.97,
arXiv:1210.1460). -/
theorem_wanted dist_sq_mul_modulus_le_epidemicDist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) {a b : V} (hab : a ≠ b) :
    (G.dist a b : ℝ) ^ 2 * G.modulus a b ≤ epidemicDist G a b

/-- **The effective-resistance lower bound** (Ericson, Poggi-Corradini and Zhang,
Corollary 6.5): `ε(a, b) ≥ d_G(a, b)² / R_eff(a, b)` for distinct vertices of a finite connected
graph.

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 6 (doi:10.2140/involve.2014.7.97,
arXiv:1210.1460). -/
theorem_wanted dist_sq_div_effectiveResistance_le_epidemicDist {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) {a b : V}
    (hab : a ≠ b) :
    (G.dist a b : ℝ) ^ 2 / G.effectiveResistance a b ≤ epidemicDist G a b

/-- **The discrepancy is at least `1`.** `δ(a, b) = R_eff(a, b) ε(a, b) / d_G(a, b)² ≥ 1` for
distinct vertices of a finite connected graph.

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 7, after Corollary 6.5
(doi:10.2140/involve.2014.7.97, arXiv:1210.1460). -/
theorem_wanted one_le_discrepancy {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) {a b : V} (hab : a ≠ b) :
    1 ≤ discrepancy G a b

open scoped Classical in
/-- **Path graphs** (Example 7.1): on the path graph with `N` vertices, `2 ≤ δ(a, b) ≤ 4` for
distinct vertices `a` and `b`.

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 7, Example 7.1
(doi:10.2140/involve.2014.7.97, arXiv:1210.1460). -/
theorem_wanted discrepancy_pathGraph (N : ℕ) (a b : Fin N) (hab : a ≠ b) :
    2 ≤ discrepancy (SimpleGraph.pathGraph N) a b ∧ discrepancy (SimpleGraph.pathGraph N) a b ≤ 4

open scoped Classical in
/-- **Stars, hub and a leaf** (Example 7.2): on the star with `m` leaves (`N = m + 1`
vertices), `δ = N = m + 1` between the hub and a leaf (`R_eff = d_G = 1` and `ε = N`).

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 7, Example 7.2
(doi:10.2140/involve.2014.7.97, arXiv:1210.1460). -/
theorem_wanted discrepancy_star_hub (m : ℕ) (i : Fin m) :
    discrepancy (completeBipartiteGraph (Fin 1) (Fin m)) (Sum.inl 0) (Sum.inr i) =
      m + 1

open scoped Classical in
/-- **Stars, two leaves** (Example 7.2): on the star with `m` leaves, `δ = m` between two distinct
leaves (`R_eff = d_G = 2` and `ε = 2 m`).

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 7, Example 7.2
(doi:10.2140/involve.2014.7.97, arXiv:1210.1460). -/
theorem_wanted discrepancy_star_leaves (m : ℕ) (i j : Fin m) (hij : i ≠ j) :
    discrepancy (completeBipartiteGraph (Fin 1) (Fin m)) (Sum.inr i) (Sum.inr j) = m

open scoped Classical in
/-- **Complete graphs** (Example 7.2): on the complete graph with `N` vertices, `δ = 2 (N - 1)`
for every pair of distinct vertices (`R_eff = 2 / N`, `d_G = 1` and `ε = N (N - 1)`).

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 7, Example 7.2
(doi:10.2140/involve.2014.7.97, arXiv:1210.1460); the source states `δ = (N - 1) / 2`, which
does not follow from its values of `R_eff` and `ε` (see the module documentation). -/
theorem_wanted discrepancy_complete (N : ℕ) (a b : Fin N) (hab : a ≠ b) :
    discrepancy (⊤ : SimpleGraph (Fin N)) a b = 2 * ((N : ℝ) - 1)

/-- **The complete graph with a pendant vertex** (Example 7.2): in the complete graph on
`N = n + 1` vertices with a pendant vertex attached to one of them, the discrepancy between the
pendant vertex and its neighbour is `N (N - 1) / 2 + 2` (`R_eff = d_G = 1` and
`ε = N (N - 1) / 2 + 2`), so it grows quadratically in `N`.

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 7, Example 7.2
(doi:10.2140/involve.2014.7.97, arXiv:1210.1460). -/
theorem_wanted discrepancy_completeWithPendant (n : ℕ) :
    discrepancy (completeWithPendant n) (some 0) none = ((n : ℝ) + 1) * n / 2 + 2

end WantedExt.Biology.Epidemiology.EpidemicQuasimetricWanted
