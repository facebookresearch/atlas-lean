/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Homotopy.Product

/-!
# The fundamental group of a product

For topological spaces `X` and `Y` and points `x : X`, `y : Y`, the two projections induce an
isomorphism of groups from the fundamental group of `X × Y` at `(x, y)` onto the product of the
fundamental groups of `X` at `x` and of `Y` at `y`. Its inverse pairs a loop in `X` with a loop in
`Y`. No path-connectedness is assumed.

## Main results

* `FundamentalGroup.prodMulEquiv`: the isomorphism
  `FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup X x × FundamentalGroup Y y`.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022),
  Proposition 1.12, p. 34. Page numbers here are those of that edition.
-/

@[expose] public section

noncomputable section

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The fundamental group of a product is the product of the fundamental groups.** Let $X$ and
$Y$ be topological spaces, $x_0 \in X$ and $y_0 \in Y$. The map sending the class of a loop $f$ in
$X \times Y$ at $(x_0, y_0)$ to the pair formed by the classes of its two coordinate loops
$p_X \circ f$ and $p_Y \circ f$, where $p_X$ and $p_Y$ are the projections, is a group isomorphism
$\pi_1(X \times Y, (x_0, y_0)) \cong \pi_1(X, x_0) \times \pi_1(Y, y_0)$; its inverse sends the
classes of loops $g$ at $x_0$ and $h$ at $y_0$ to the class of the loop $s \mapsto (g(s), h(s))$.
No path-connectedness is assumed here.

Source: A. Hatcher, *Algebraic Topology* (online edition), Proposition 1.12, p. 34
(states the isomorphism for path-connected factors). -/
def prodMulEquiv (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup X x × FundamentalGroup Y y where
  toFun p := (map (ContinuousMap.fst) (x, y) p, map (ContinuousMap.snd) (x, y) p)
  invFun q := fromPath (Path.Homotopic.prod (toPath q.1) (toPath q.2))
  left_inv p := by
    change fromPath (Path.Homotopic.prod (Path.Homotopic.projLeft (toPath p))
      (Path.Homotopic.projRight (toPath p))) = p
    rw [Path.Homotopic.prod_projLeft_projRight]
  right_inv q := by
    obtain ⟨q₁, q₂⟩ := q
    refine Prod.ext ?_ ?_
    · change fromPath (Path.Homotopic.projLeft
        (Path.Homotopic.prod (toPath q₁) (toPath q₂))) = q₁
      rw [Path.Homotopic.projLeft_prod]
    · change fromPath (Path.Homotopic.projRight
        (Path.Homotopic.prod (toPath q₁) (toPath q₂))) = q₂
      rw [Path.Homotopic.projRight_prod]
  map_mul' p q := by
    refine Prod.ext ?_ ?_
    · exact (map (ContinuousMap.fst) (x, y)).map_mul p q
    · exact (map (ContinuousMap.snd) (x, y)).map_mul p q

/-- **First coordinate of the product isomorphism.** For a class $[f] \in \pi_1(X \times Y,
(x_0, y_0))$, the first component of its image under the product isomorphism is the class of the
loop $p_X \circ f$ in $\pi_1(X, x_0)$. Here $p_X$ is the first projection. -/
@[simp]
theorem prodMulEquiv_apply_fst (x : X) (y : Y) (p : FundamentalGroup (X × Y) (x, y)) :
    (prodMulEquiv x y p).1 = map (ContinuousMap.fst) (x, y) p :=
  rfl

/-- **Second coordinate of the product isomorphism.** For a class $[f] \in \pi_1(X \times Y,
(x_0, y_0))$, the second component of its image under the product isomorphism is the class of the
loop $p_Y \circ f$ in $\pi_1(Y, y_0)$. Here $p_Y$ is the second projection. -/
@[simp]
theorem prodMulEquiv_apply_snd (x : X) (y : Y) (p : FundamentalGroup (X × Y) (x, y)) :
    (prodMulEquiv x y p).2 = map (ContinuousMap.snd) (x, y) p :=
  rfl

/-- **Inverse of the product isomorphism on loops.** For loops $g$ in $X$ at $x_0$ and $h$ in $Y$
at $y_0$, the inverse of the product isomorphism sends the pair $([g], [h])$ to the class of the
loop $s \mapsto (g(s), h(s))$ in $X \times Y$ at $(x_0, y_0)$. -/
@[simp]
theorem prodMulEquiv_symm_mk (x : X) (y : Y) (g : Path x x) (h : Path y y) :
    (prodMulEquiv x y).symm (fromPath (Path.Homotopic.Quotient.mk g),
      fromPath (Path.Homotopic.Quotient.mk h)) =
      fromPath (Path.Homotopic.Quotient.mk (g.prod h)) :=
  rfl

end FundamentalGroup

end
