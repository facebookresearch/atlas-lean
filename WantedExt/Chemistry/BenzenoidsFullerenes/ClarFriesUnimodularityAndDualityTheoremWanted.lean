/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Domains.Chemistry.BenzenoidsFullerenes.BenzenoidFullereneModels

/-!
# Abeledo–Atkinson Clar–Fries LP integrality and duality theorem

The Clar number of a Kekuléan benzenoid equals the optimum of the linear-programming
relaxation of the Hansen–Zheng integer program, because its constraint matrix is unimodular;
LP duality gives a min–max formula, and the Clar number never exceeds the Fries number.

The constraint matrix $\mathbf A$ has rows indexed by the vertices of the benzenoid system $B$
and columns by the disjoint union of the hexagons and the edges of $B$; a column vector
$z = (x, y)$ lists a value $x_s$ for each hexagon $s$ and a value $y_e$ for each edge $e$.

## References

H. Abeledo and G. W. Atkinson, *Unimodularity of the Clar number problem*, Linear Algebra and its
Applications 420 (2007), 441–448, https://doi.org/10.1016/j.laa.2006.07.026 (not read; unverified);
P. Hansen and M. Zheng, *The Clar number of a benzenoid hydrocarbon and linear programming*, Journal
of Mathematical Chemistry 15 (1994), 93–107, https://doi.org/10.1007/bf01277551 (not read;
unverified); E. Bérczi-Kovács and A. Frank, *A network flow approach to a common generalization of
Clar and Fries numbers*, Discrete Mathematics 347 (2024), 114145,
https://doi.org/10.1016/j.disc.2024.114145, read as arXiv:2307.03285v2; E. R. Bérczi-Kovács and
A. Bernáth, *The complexity of the Clar number problem and an FPT algorithm*, arXiv:1508.06889v1
(2015).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Chemistry.BenzenoidsFullerenes

open Domains.Chemistry.BenzenoidsFullerenes

/-- Clar–Fries, part 1: for a benzenoid system $B$ with $K(B) > 0$, the largest value of
$\sum_s x_s$ over the vectors $z = (x, y)$ with all entries $0$ or $1$ and
$\mathbf A z = \mathbf 1$, the Hansen–Zheng integer program, is the Clar number
$\mathrm{Cl}(B)$.

Source: P. Hansen and M. Zheng, *The Clar number of a benzenoid hydrocarbon and linear programming*,
Journal of Mathematical Chemistry 15 (1994), 93–107, https://doi.org/10.1007/bf01277551 (not read;
unverified), as cited in E. Bérczi-Kovács and A. Frank, *A network flow approach to a common
generalization of Clar and Fries numbers*, Discrete Mathematics 347 (2024), 114145,
https://doi.org/10.1016/j.disc.2024.114145, read as arXiv:2307.03285v2, §1, p. 2, where the vectors
with entries $0$ or $1$ of the polyhedron of nonnegative solutions of $F x' + Q x'' = \mathbf 1$
give the Clar sets. -/
public theorem_wanted clarFries_integerProgram (B : BenzenoidSystem) [DecidableRel B.graph.Adj]
    (hK : 0 < kekuleCount B.graph) :
    IsGreatest {n : ℤ | ∃ z : B.Hexagon ⊕ B.graph.edgeSet → ℤ, (∀ c, z c = 0 ∨ z c = 1) ∧
      (clarFriesMatrix B).mulVec z = (fun _ => 1) ∧ ∑ s : B.Hexagon, z (Sum.inl s) = n}
      (B.clarNumber : ℤ)

/-- Clar–Fries, part 2 (unimodularity): for a benzenoid system $B$ with $K(B) > 0$ and $n$
vertices, the matrix $\mathbf A$, read over $\mathbb Q$, has rank $n - 1$; and for every vertex
$r$ the matrix $\mathbf A'$ obtained from $\mathbf A$ by deleting the row of $r$ has rank
$n - 1$, and every square matrix formed by $n - 1$ columns of $\mathbf A'$, chosen with
repetitions allowed, whose determinant is nonzero has determinant $1$ or $-1$.

Source: H. Abeledo and G. W. Atkinson, *Unimodularity of the Clar number problem*, Linear Algebra
and its Applications 420 (2007), 441–448, https://doi.org/10.1016/j.laa.2006.07.026, Theorem 3.5
(not read; unverified), as cited in E. Bérczi-Kovács and A. Frank, *A network flow approach to a
common generalization of Clar and Fries numbers*, Discrete Mathematics 347 (2024), 114145,
https://doi.org/10.1016/j.disc.2024.114145, read as arXiv:2307.03285v2, §1, p. 2, and in
E. R. Bérczi-Kovács and A. Bernáth, *The complexity of the Clar number problem and an FPT
algorithm*, arXiv:1508.06889v1 (2015), §3, p. 4, which state that the constraint matrix is
unimodular; the statement here spells unimodularity out by ranks and by the maximal minors after one
row is deleted. -/
public theorem_wanted clarFries_unimodular (B : BenzenoidSystem) [DecidableRel B.graph.Adj]
    (hK : 0 < kekuleCount B.graph) :
    ((clarFriesMatrix B).map (Int.cast : ℤ → ℚ)).rank = B.vertices.card - 1 ∧
      ∀ r : B.Vertex,
        (((clarFriesMatrix B).submatrix (fun v : {v : B.Vertex // v ≠ r} => v.1) id).map
          (Int.cast : ℤ → ℚ)).rank = B.vertices.card - 1 ∧
        ∀ c : {v : B.Vertex // v ≠ r} → B.Hexagon ⊕ B.graph.edgeSet,
          ((clarFriesMatrix B).submatrix (fun v : {v : B.Vertex // v ≠ r} => v.1) c).det ≠ 0 →
            ((clarFriesMatrix B).submatrix (fun v : {v : B.Vertex // v ≠ r} => v.1) c).det = 1 ∨
              ((clarFriesMatrix B).submatrix (fun v : {v : B.Vertex // v ≠ r} => v.1) c).det = -1

/-- Clar–Fries, part 2 (integrality): for a benzenoid system $B$ with $K(B) > 0$, every extreme
point of the polytope of real vectors $z \ge 0$ with $\mathbf A z = \mathbf 1$ has all entries
$0$ or $1$, and the largest value of $\sum_s x_s$ over the real vectors $z = (x, y) \ge 0$ with
$\mathbf A z = \mathbf 1$ is $\mathrm{Cl}(B)$.

Source: P. Hansen and M. Zheng, *The Clar number of a benzenoid hydrocarbon and linear programming*,
Journal of Mathematical Chemistry 15 (1994), 93–107, https://doi.org/10.1007/bf01277551 (not read;
unverified), as cited in E. Bérczi-Kovács and A. Frank, *A network flow approach to a common
generalization of Clar and Fries numbers*, Discrete Mathematics 347 (2024), 114145,
https://doi.org/10.1016/j.disc.2024.114145, read as arXiv:2307.03285v2, §1, p. 2, which conjectured
that the polyhedron is integral; H. Abeledo and G. W. Atkinson, *Unimodularity of the Clar number
problem*, Linear Algebra and its Applications 420 (2007), 441–448,
https://doi.org/10.1016/j.laa.2006.07.026, Theorem 3.5 (not read; unverified), as cited there, which
with the theorem of Hoffman and Kruskal proves it. -/
public theorem_wanted clarFries_relaxation (B : BenzenoidSystem) [DecidableRel B.graph.Adj]
    (hK : 0 < kekuleCount B.graph) :
    (∀ z ∈ Set.extremePoints ℝ {z : B.Hexagon ⊕ B.graph.edgeSet → ℝ |
        0 ≤ z ∧ ((clarFriesMatrix B).map (Int.cast : ℤ → ℝ)).mulVec z = fun _ => 1},
      ∀ c, z c = 0 ∨ z c = 1) ∧
    IsGreatest {a : ℝ | ∃ z : B.Hexagon ⊕ B.graph.edgeSet → ℝ, 0 ≤ z ∧
      ((clarFriesMatrix B).map (Int.cast : ℤ → ℝ)).mulVec z = (fun _ => 1) ∧
      ∑ s : B.Hexagon, z (Sum.inl s) = a} (B.clarNumber : ℝ)

/-- Clar–Fries, part 3 (duality): for a benzenoid system $B$ with vertex set $V$ and $K(B) > 0$,

$$\mathrm{Cl}(B) = \min\Big\{\sum_{v \in V} w_v : w \in \mathbb R^V,\ \sum_{v \in V(s)} w_v \ge 1
\text{ for every hexagon } s,\ w_u + w_v \ge 0 \text{ for every edge } uv\Big\},$$

where $V(s)$ is the vertex set of the hexagon $s$.

Source: H. Abeledo and G. W. Atkinson, *Unimodularity of the Clar number problem*, Linear Algebra
and its Applications 420 (2007), 441–448, https://doi.org/10.1016/j.laa.2006.07.026, Theorem 3.5
(not read; unverified), as cited in E. Bérczi-Kovács and A. Frank, *A network flow approach to a
common generalization of Clar and Fries numbers*, Discrete Mathematics 347 (2024), 114145,
https://doi.org/10.1016/j.disc.2024.114145, read as arXiv:2307.03285v2, §1, p. 2, which notes that
the dual polyhedron is then integral as well; the min–max formula is derived here from the duality
theorem of linear programming. -/
public theorem_wanted clarFries_duality (B : BenzenoidSystem) (hK : 0 < kekuleCount B.graph) :
    IsLeast {a : ℝ | ∃ w : B.Vertex → ℝ,
      (∀ s : B.Hexagon,
        1 ≤ ∑ v ∈ Finset.univ.filter (fun v : B.Vertex => v.1 ∈ hexagonVertices s.1), w v) ∧
      (∀ u v : B.Vertex, B.graph.Adj u v → 0 ≤ w u + w v) ∧ ∑ v, w v = a} (B.clarNumber : ℝ)

/-- Clar–Fries, part 4: every benzenoid system $B$ with $K(B) > 0$ has
$\mathrm{Cl}(B) \le \mathrm{Fr}(B)$.

Source: derived here from the definitions in E. Bérczi-Kovács and A. Frank, *A network flow approach
to a common generalization of Clar and Fries numbers*, Discrete Mathematics 347 (2024), 114145,
https://doi.org/10.1016/j.disc.2024.114145, read as arXiv:2307.03285v2, §1, p. 2: every Clar set is
a Fries set. -/
public theorem_wanted clarNumber_le_friesNumber (B : BenzenoidSystem)
    (hK : 0 < kekuleCount B.graph) : B.clarNumber ≤ B.friesNumber

/-- For a benzenoid system $B$ with $K(B) = 0$, no vector $z$ with all entries $0$ or $1$
satisfies $\mathbf A z = \mathbf 1$.

Source: derived here: a solution with entries $0$ or $1$ selects disjoint hexagons and a perfect
matching of the remaining vertices, which together with a perfect matching of each selected hexagon
gives a perfect matching of $B$; the program is that of P. Hansen and M. Zheng, *The Clar number of
a benzenoid hydrocarbon and linear programming*, Journal of Mathematical Chemistry 15 (1994),
93–107, https://doi.org/10.1007/bf01277551 (not read; unverified), as cited in E. Bérczi-Kovács and
A. Frank, *A network flow approach to a common generalization of Clar and Fries numbers*, Discrete
Mathematics 347 (2024), 114145, https://doi.org/10.1016/j.disc.2024.114145, read as
arXiv:2307.03285v2, §1, p. 2. -/
public theorem_wanted clarFries_infeasible (B : BenzenoidSystem) [DecidableRel B.graph.Adj]
    (hK : kekuleCount B.graph = 0) :
    ¬ ∃ z : B.Hexagon ⊕ B.graph.edgeSet → ℤ, (∀ c, z c = 0 ∨ z c = 1) ∧
      (clarFriesMatrix B).mulVec z = fun _ => 1

end WantedExt.Chemistry.BenzenoidsFullerenes
