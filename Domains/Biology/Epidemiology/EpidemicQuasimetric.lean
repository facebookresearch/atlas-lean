/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EffectiveResistanceModulus
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The epidemic quasimetric of a graph

For a finite connected graph `G` with graph distance `d_G`, the epidemic quasimetric between `x`
and `y` is the number of contacts exposed if an epidemic started at `x` spreads until it reaches
`y`, or vice versa: with `Ω(x, r)` the subgraph induced by the ball `{v | d_G(x, v) ≤ r}` and
`|Ω(x, r)|` its number of edges,
`ε(x, y) = |Ω(x, d_G(x, y))| + |Ω(y, d_G(x, y))|`.
The *discrepancy* `δ(a, b) = R_eff(a, b) ε(a, b) / d_G(a, b)²` compares it with the effective
resistance (`SimpleGraph.effectiveResistance`).

## Main definitions

* `ballEdgeCount G x r`: the number of edges of `G` with both ends in the ball of radius `r` about
  `x`, `|Ω(x, r)|`;
* `epidemicDist G x y`: the epidemic quasimetric `ε(x, y)`;
* `discrepancy G a b`: `R_eff(a, b) ε(a, b) / d_G(a, b)²`;
* `completeWithPendant n`: the complete graph on `n + 1` vertices with a pendant vertex attached to
  one of them.

## Main results

* `epidemicDist_comm`: `ε` is symmetric.

## References

* J. Ericson, P. Poggi-Corradini and H. Zhang, *Effective resistance on graphs and the Epidemic
  quasimetric*, Involve 7 (2014) 97–124, doi:10.2140/involve.2014.7.97 (arXiv:1210.1460),
  Sections 3 and 7.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.EpidemicQuasimetric

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- **The size of a ball.** `ballEdgeCount G x r = |Ω(x, r)|`: the number of edges of the subgraph
of `G` induced by the vertices at graph distance at most `r` from `x`.

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 3 (doi:10.2140/involve.2014.7.97,
arXiv:1210.1460). -/
noncomputable def ballEdgeCount (x : V) (r : ℕ) : ℕ :=
  (G.edgeFinset.filter fun e => ∀ v ∈ e, G.dist x v ≤ r).card

/-- **The epidemic quasimetric** `ε(x, y) = |Ω(x, d_G(x, y))| + |Ω(y, d_G(x, y))|`.

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 3 (doi:10.2140/involve.2014.7.97,
arXiv:1210.1460). -/
noncomputable def epidemicDist (x y : V) : ℕ :=
  ballEdgeCount G x (G.dist x y) + ballEdgeCount G y (G.dist x y)

/-- **The discrepancy** `δ(a, b) = R_eff(a, b) ε(a, b) / d_G(a, b)²` between the epidemic
quasimetric and the effective resistance.

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 7 (doi:10.2140/involve.2014.7.97,
arXiv:1210.1460). -/
noncomputable def discrepancy (a b : V) : ℝ :=
  G.effectiveResistance a b * epidemicDist G a b / (G.dist a b : ℝ) ^ 2

/-- The epidemic quasimetric is symmetric. -/
theorem epidemicDist_comm (x y : V) : epidemicDist G x y = epidemicDist G y x := by
  unfold epidemicDist
  rw [SimpleGraph.dist_comm, add_comm]

/-- **The complete graph on `n + 1` vertices with a pendant vertex.** The vertices are the
`n + 1` vertices of the complete graph, `some i`, and a new vertex `none` adjacent only to
`some 0`. -/
def completeWithPendant (n : ℕ) : SimpleGraph (Option (Fin (n + 1))) :=
  SimpleGraph.fromRel fun x y => (x ≠ none ∧ y ≠ none) ∨ (x = none ∧ y = some 0)

noncomputable instance (n : ℕ) : DecidableRel (completeWithPendant n).Adj :=
  Classical.decRel _

end Domains.Biology.Epidemiology.EpidemicQuasimetric
