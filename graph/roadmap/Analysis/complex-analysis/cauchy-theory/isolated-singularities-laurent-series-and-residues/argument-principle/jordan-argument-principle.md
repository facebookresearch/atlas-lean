# The argument principle with continuous boundary values

Let $D\subset\mathbb C$ be a bounded Jordan domain. Let $F,G:\overline D\to\mathbb C$ be continuous on $\overline D$ and holomorphic in $D$. Suppose $F+G$ has no zero on $\partial D$. Write $\gamma:[0,1]\to\partial D$ for a single counterclockwise traversal of the boundary.

If $\theta$ is a continuous real argument of $(F+G)\circ\gamma$, then

$$
\frac{\theta(1)-\theta(0)}{2\pi}=N_D(F+G),
$$

where $N_D$ counts zeros in $D$ with multiplicity. The left side is a change of argument, not a contour integral requiring a smooth boundary or a derivative on it.

## Depends on

- [Plane domain](../../../geometric-function-theory/univalent-functions/hayman-problem694-source-formulation/is-plane-domain.md)
- [Jordan curves in the plane](../../../../../Dynamics/complex-dynamics/parameter-space-of-cubic-polynomials/is-jordan-curve.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Closure of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Continuous map](../../../../../Topology/topological-spaces/continuous-map.md)
- [Complex derivative at a point](../../cauchy-riemann-equations/complex-derivative.md)
- [Argument of a complex number](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/argument-of-a-complex-number.md)
- [Factorization and multiplicity at a holomorphic zero](../local-normal-form-of-holomorphic-functions/factorization-at-a-holomorphic-zero.md)

## Proof depends on

- [Winding under a homotopy of closed paths](../../winding-numbers-of-closed-piecewise-c1-paths/winding-under-homotopy.md)
- [Variation of the argument on a piecewise smooth Jordan contour](../winding-number-image-eq-zeros-sub-poles.md)

## Expansion

Isolate the interior-curve approximation: choose a simple piecewise smooth curve inside $D$ enclosing the zeros and deform the boundary to it in a neighbourhood where $F+G$ does not vanish. The contour formula applies to the interior curve. Belyaev illustrates this passage for inverse boundary correspondence; that theorem's boundary bijection is not a hypothesis of the zero count.

## Sources

- J. Globevnik, [*The argument principle and holomorphic extendibility*](https://arxiv.org/pdf/math/0405409v1#page=1), *Journal d'Analyse Mathématique* 94 (2004), 385–395, §1, paragraph after Theorem 1.1 across pp. 1–2 of the author's version. This is the one-boundary-component case, with $F$ the extension of the boundary function and $G$ the summand in the domain algebra.
- J. Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=136), v1.10 (2026), §5.4, Theorem 5.4.1 and the discussion on pp. 136–137, for multiplicities and the change-of-argument interpretation on interior contours.
- D. Belyaev, [*C4.8 Complex Analysis: conformal maps and geometry*](https://courses.maths.ox.ac.uk/pluginfile.php/83912/mod_resource/content/0/C4_8_lecture_notes.pdf#page=34), May 15, 2018, §2.7, proof of Theorem 2.7.11, pp. 34–35, for the deformation to an interior curve in the boundary-bijection setting.
