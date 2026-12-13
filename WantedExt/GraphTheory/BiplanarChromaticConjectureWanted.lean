/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import MathlibExt.Combinatorics.SimpleGraph.Planarity

/-!
# Gethner's conjecture for the maximum chromatic number of biplanar graphs (Earth–Moon problem)

Records Gethner's (2018) conjecture that the maximum chromatic number of a finite biplanar graph
is $11$ (optimization constant `27b`, reusing `SimpleGraph.IsPlanar`).
-/

@[expose] public section

namespace MathlibExt.GraphTheory.BiplanarChromaticConjectureWanted

/-- **Biplanar simple graph.** A simple graph $G$ on vertex type $V$ is biplanar (thickness at
most $2$) if it is the union $G = G_1 \sqcup G_2$ of two straight-line planar simple graphs on
$V$ (`SimpleGraph.IsPlanar`, equivalent to topological planarity for finite simple graphs by Fáry's
theorem). -/
def IsBiplanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ G₁ G₂ : SimpleGraph V, G₁.IsPlanar ∧ G₂.IsPlanar ∧ G = G₁ ⊔ G₂

/-- **Gethner's biplanar chromatic number conjecture (Earth–Moon problem).** Every finite biplanar
simple graph admits a proper $11$-coloring, and there exists a finite biplanar simple graph that
admits no proper $10$-coloring; equivalently, the maximum chromatic number $C_{27b}$ of a finite
biplanar graph equals $11$.

As of 13 December 2026, *Optimization Constants in Mathematics* (constant 27b, commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`) records the established range
$9 \le C_{27b} \le 12$ (upper bound $12$ from Ringel, 1959; lower bound $9$ from Sulanke's
join $K_6 + C_5$, reported in Gardner, 1980), and Gethner's conjecture $C_{27b} = 11$ (2018)
remains open; this `theorem_wanted` target neither proves nor assumes it.

Source: G. Ringel, *Färbungsprobleme auf Flächen und Graphen*, Math. Monogr. **2**, VEB Deutscher
Verlag der Wissenschaften (1959); M. Gardner, *The coloring of unusual maps leads into uncharted
territory*, Scientific American **242**(2) (1980), 14–23; E. Gethner, *To the Moon and beyond*, in
*Graph Theory: Favorite Conjectures and Open Problems, II*, Springer (2018), 115–133,
https://doi.org/10.1007/978-3-319-97686-0_11; D. Davis, P. Ivanisvili, T. Tao and contributors,
*Optimization Constants in Mathematics* (2026), constant 27b at commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/27b.md. -/
public theorem_wanted gethnerBiplanarChromaticConjecture :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsBiplanar G → Nonempty (G.Coloring (Fin 11))) ∧
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)), IsBiplanar G ∧ IsEmpty (G.Coloring (Fin 10)))

end MathlibExt.GraphTheory.BiplanarChromaticConjectureWanted
