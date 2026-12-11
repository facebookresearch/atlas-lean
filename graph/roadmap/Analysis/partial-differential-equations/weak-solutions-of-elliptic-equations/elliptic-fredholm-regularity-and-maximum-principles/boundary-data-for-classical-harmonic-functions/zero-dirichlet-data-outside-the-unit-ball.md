# Zero Dirichlet data outside the unit ball

Let $n\ge2$ and put $D=\{x\in\mathbb R^n:\lVert x\rVert>1\}$, using Euclidean distance from the origin. The following function is harmonic in $D$, extends continuously to $\overline D$ with value zero on the unit sphere, and is not identically zero:

$$
u(x)=\begin{cases}
\log\lVert x\rVert,&n=2,\\
\lVert x\rVert^{2-n}-1,&n\ge3.
\end{cases}
$$

In particular, without an additional condition at infinity, the boundary value zero does not determine a unique harmonic function in $D$.

## Depends on

- [Is Harmonic On](../../../../not-yet-classified/amr22-problem3027/is-harmonic-on.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Unit sphere in Euclidean space](../../../../../Topology/manifolds-geometric-topology/annulus-theorem/sph.md)
- [Real logarithm](../../../../special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [Harmonic On Nhd log norm of finrank eq two](../../../../potential-theory/fundamental-solutions-of-the-laplacian/harmonic-on-nhd-log-norm-of-finrank-eq-t.md)
- [The Newtonian kernel is harmonic away from the origin](../../../../potential-theory/fundamental-solutions-of-the-laplacian/harmonic-on-nhd-one-div-norm-pow-sub-two.md)

## Expansion

Attach the invariance of the Laplacian under addition of a constant, used for the shifted power profile (Kinnunen, §4.3, Example 4.11, p. 104, and §4.4, p. 108).

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§4.10, Remark 4.57(3), p. 135](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=138) (nonzero solutions for zero boundary data outside the closed unit ball).
- Kinnunen, [§4.4, pp. 107–108, calculation preceding Definition 4.16](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=110) (the logarithmic and power radial solutions, including additive constants).

## Related topics

- [Constant Dirichlet data on a bounded smooth set](constant-dirichlet-data-on-a-bounded-smooth-set.md)
