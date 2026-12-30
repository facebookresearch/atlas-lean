# Strip functions for complex interpolation

Let $(A_0,A_1)$ be a compatible complex Banach couple with sum $\Sigma=A_0+A_1$.
Identify each $A_j$ with its image in $\Sigma$, retaining its own norm. Write
$S=\{z\in\mathbb C:0\le\operatorname{Re}z\le1\}$.

The space $\mathcal F(A_0,A_1)$ consists of the functions $F:S\to\Sigma$ that are
bounded and continuous in the sum norm, holomorphic on the open strip
$0<\operatorname{Re}z<1$, and satisfy the following boundary conditions. For each
$j\in\{0,1\}$ the trace $F_j(t)=F(j+it)$ takes values in $A_j$, is continuous as a
map $\mathbb R\to A_j$ and satisfies $\|F_j(t)\|_{A_j}\to0$ as $|t|\to\infty$.

The boundary norm is

$$
\|F\|_{\mathcal F}=\max_{j\in\{0,1\}}\sup_{t\in\mathbb R}\|F_j(t)\|_{A_j}.
$$

## Depends on

- [Sum of a compatible Banach couple](compatible-sum.md)
- [Bounded continuous functions](../../../../Topology/function-spaces/bounded-continuous-functions/bounded-continuous-functions.md)
- [Complex differentiability at a point](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/differentiability-at-a-point.md)
- [Continuous maps tending to zero at infinity](../../../../Topology/function-spaces/continuous-functions-vanishing-at-infinity/continuous-maps-tending-to-zero-at-infinity.md)
- [Supremum norm](../../../../Topology/function-spaces/bounded-continuous-functions/the-sup-norm-of-a-bounded-continuous-function.md)

## Proof depends on

None.

## Sources

- Jöran Bergh and Jörgen Löfström, *Interpolation Spaces: An Introduction*, Springer-Verlag,
  1976, §4.1, printed pp. 87–88, Lemma 4.1.1 and Theorem 4.1.2.
- [Edition and statement-source evidence](../../../../../sources/classical-functional-analysis-source-evidence.md).
