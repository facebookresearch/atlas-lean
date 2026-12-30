# Complex interpolation of Banach couples

Let $(A_0,A_1)$ be complex Banach spaces continuously and injectively embedded in one
Hausdorff topological vector space, with the Banach sum norm
$\inf_{x=x_0+x_1}(\|x_0\|+\|x_1\|)$.
Let $\mathcal F(A_0,A_1)$ consist of bounded continuous functions from the closed strip
$0\le\operatorname{Re}z\le1$ to $A_0+A_1$, holomorphic in its interior, whose boundary
curves $t\mapsto F(j+it)$ are continuous in $A_j$ and tend to $0$ in $A_j$ as
$|t|\to\infty$, for $j=0,1$. Give this space the maximum of the two boundary supremum norms.

For $0<\theta<1$, the image $[A_0,A_1]_\theta=\{F(\theta):F\in\mathcal F(A_0,A_1)\}$,
with the quotient norm $\inf_{F(\theta)=x}\|F\|_{\mathcal F}$, is a Banach space.
If another compatible complex couple $(B_0,B_1)$ and a linear map
$T:A_0+A_1\to B_0+B_1$ satisfy $T(A_j)\subseteq B_j$ and endpoint norm bounds
$M_j\ge0$, then $T:[A_0,A_1]_\theta\to[B_0,B_1]_\theta$ has norm at most
$M_0^{1-\theta}M_1^\theta$. Positive powers of $0$ are $0$.

## Idea

A vector is represented by a holomorphic path whose two boundaries lie in the endpoint
spaces. The three-lines inequality controls evaluation inside the strip, and composition
with $T$ transfers the endpoint bounds.

## Depends on

- [Normed vector spaces](../../normed-spaces/normed-space.md)
- [Complete uniform spaces](../../../../Topology/uniform-spaces/complete-space.md)
- [Sum of a compatible Banach couple](compatible-sum.md)
- [Strip functions and their boundary norm](strip-functions.md)
- [Evaluation and the complex interpolation space](interpolation-space.md)
- [Bounded linear operators and the operator norm](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Norm-preserving Hahn–Banach extension](../../duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-norm-preserving-extension.md)
- [Hadamard three-lines inequality](three-lines.md)
- [Completeness of the strip-function space](strip-completeness.md)
- [Quotient seminorm as distance to a subspace](../../duality-and-weak-topologies/hahn-banach-theorem/norm-mk-ql-apply.md)
- [Completeness of a quotient by a submodule](quotient-completeness.md)

## Expansion

Link the bound for evaluation into the sum, completeness of the evaluation image
in the quotient norm, and the exact operator estimate including zero endpoint bounds.

## Sources

- Jöran Bergh and Jörgen Löfström, *Interpolation Spaces: An Introduction*, Springer-Verlag,
  1976, [The Complex Interpolation Method](https://link.springer.com/chapter/10.1007/978-3-642-66451-9_4).
- [Edition and statement-source evidence](../../../../../sources/classical-functional-analysis-source-evidence.md).
