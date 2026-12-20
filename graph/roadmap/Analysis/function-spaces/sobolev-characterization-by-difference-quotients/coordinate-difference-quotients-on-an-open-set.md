# Coordinate difference quotients on an open set

Let $\Omega\subseteq\mathbb R^n$ be open and let $u$ be real and locally Lebesgue-integrable there, meaning $|u|$ is integrable on every compact subset of $\Omega$. Let $V$ be an open set whose closure is compact and contained in $\Omega$. For a real step $h$ with $0<|h|<\operatorname{dist}(V,\partial\Omega)$ and $x\in V$, the coordinate difference quotients are

$$
D^h_j u(x)=\frac{u(x+h e_j)-u(x)}{h},\qquad j=1,\ldots,n.
$$

Here $e_j$ is the $j$th coordinate unit vector. Write $D^hu=(D^h_1u,\ldots,D^h_nu)$; the same scalar step is used in every coordinate, not a simultaneous displacement in all directions. The distance is the infimum of $|x-z|$ for $x\in V$ and $z\in\partial\Omega$. On all of $\mathbb R^n$ there is no boundary restriction: any $h\ne0$ is allowed.

## Depends on

- [Real $n$-space with the Euclidean norm](../radial-sobolev-embedding/rn.md): the standard coordinate axes specify the translations.
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md): the closure of the smaller open set is compact inside the larger one.
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md): the allowed step size is less than the distance to the boundary of the larger set.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §2.5, “Difference quotients”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=54), Department of Mathematics, Aalto University, 2026, Definition 2.31 and the whole-space observation following it, printed p. 51.

## Related topics

- [Error of the one-sided difference quotient](../../numerical-analysis/quadrature-interpolation-and-differentiation/numerical-differentiation/one-sided-difference-quotient-error.md): the one-variable numerical formula estimates a classical derivative under a twice-differentiability hypothesis.
