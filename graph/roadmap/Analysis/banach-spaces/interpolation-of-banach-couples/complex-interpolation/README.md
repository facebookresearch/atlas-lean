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

## Statements

- [Complex interpolation of Banach couples](main.md)
- [Sum of a compatible Banach couple](compatible-sum.md)
- [Strip functions for complex interpolation](strip-functions.md)
- [Hadamard three-lines inequality](three-lines.md)
- [Completeness of bounded continuous functions](bounded-functions-completeness.md)
- [Completeness of continuous functions vanishing at infinity](vanishing-functions-completeness.md)
- [Completeness of a quotient by a submodule](quotient-completeness.md)
- [Completeness of the strip-function space](strip-completeness.md)
- [Evaluation and the complex interpolation space](interpolation-space.md)

## In Mathlib

- [The product norm for exponent one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Lp/ProdLp.lean#L792 "WithLp.prod_norm_eq_of_L1")
- [Completeness of the product of two complete spaces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Lp/ProdLp.lean#L541 "WithLp.instProdCompleteSpace")
- [Closed kernel of a continuous linear map into a Hausdorff space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Basic.lean#L669 "ContinuousLinearMap.isClosed_ker")
- [The norm on a quotient by a closed submodule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/Quotient.lean#L432 "Submodule.Quotient.normedAddCommGroup")
- [Scalar multiplication on a seminormed quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/Quotient.lean#L465 "Submodule.Quotient.normedSpace")
