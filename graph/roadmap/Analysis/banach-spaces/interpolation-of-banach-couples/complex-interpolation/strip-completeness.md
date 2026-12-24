# Completeness of the strip-function space

For a compatible complex Banach couple $(A_0,A_1)$, consider the space
$\mathcal F(A_0,A_1)$ of bounded continuous maps from the strip
$0\le\operatorname{Re}z\le1$ into $A_0+A_1$ with the sum norm, holomorphic in
the interior. Require for each $j=0,1$ that $t\mapsto F(j+it)$ be continuous
from $\mathbb R$ into $A_j$ and tend to zero in $A_j$ as $|t|\to\infty$.
Then $\mathcal F(A_0,A_1)$ is a complex Banach space for the boundary norm

$$
\|F\|_{\mathcal F}=\max_{j\in\{0,1\}}\sup_{t\in\mathbb R}\|F(j+it)\|_{A_j}.
$$

## Depends on

- [Strip functions for complex interpolation](strip-functions.md)
- [Normed vector spaces](../../normed-spaces/normed-space.md)
- [Complete uniform spaces](../../../../Topology/uniform-spaces/complete-space.md)

## Proof depends on

- [Completeness of a quotient by a submodule](quotient-completeness.md)
- [Hadamard three-lines inequality](three-lines.md)
- [Completeness of bounded continuous functions](bounded-functions-completeness.md)
- [Completeness of continuous functions vanishing at infinity](vanishing-functions-completeness.md)
- [Locally uniform limits of holomorphic functions](../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md)

## Expansion

The remaining results are completeness of $A_0+A_1$ in the sum norm and the
uniform evaluation bound $\|F(z)\|_{A_0+A_1}\le\|F\|_{\mathcal F}$ on the closed strip.

## Sources

- Jöran Bergh and Jörgen Löfström, *Interpolation Spaces: An Introduction*, Springer-Verlag,
  1976, §4.1, printed pp. 87–88, Lemma 4.1.1 and Theorem 4.1.2.
- [Edition and statement-source evidence](../../../../../sources/classical-functional-analysis-source-evidence.md).
