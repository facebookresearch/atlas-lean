# Tracial ultraproducts and ultrapowers

Let $(N_n,\tau_n)$ be tracial von Neumann algebras indexed by the positive integers, and let $\mathcal U$ be a nonprincipal ultrafilter on that set. Use the algebra $B$ of sequences $x=(x_n)$ with $x_n\in N_n$ and $\sup_n\|x_n\|<\infty$, with coordinatewise operations and the supremum of the operator norms.

The **tracial ultraproduct** $\prod_{n\to\mathcal U}(N_n,\tau_n)$ is the quotient $B/I_2$ with trace $\tau_{\mathcal U}$, where

$$
I_2=\left\{x\in B:\lim_{n\to\mathcal U}\|x_n\|_{2,\tau_n}=0\right\},
\qquad
\tau_{\mathcal U}([x])=\lim_{n\to\mathcal U}\tau_n(x_n).
$$

Thus $[x]=[y]$ means that for every $\varepsilon>0$ the set of $n$ with $\tau_n((x_n-y_n)^*(x_n-y_n))<\varepsilon$ belongs to $\mathcal U$.

For the constant family $(N,\tau)$ this is the **tracial ultrapower** $N^{\mathcal U}$, with diagonal map $a\mapsto[(a,a,\ldots)]$. For $N_n=M_n(\mathbb C)$ with $\tau_n=\operatorname{Tr}/n$, the notation is $\mathbb M^{\mathcal U}$.

## Depends on

- [Tracial von Neumann algebras and the 2-norm](tracial-algebra.md)
- [Operator norm](../../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Bounded families of operators ($\ell^\infty$ membership)](../../../../../banach-spaces/sequence-spaces/membership-in-an-space/the-three-exponent-cases-for-a-family-of-vectors.md)
- [Ultrafilters](../../../../../../Order/filters/filter-bases/ultrafilters/ultrafilters.md)
- [Filter limits](../../../../../../Order/filters/filter-bases/the-preimage-criterion-for-filter-limits/the-preimage-criterion-for-filter-limits.md)
- [Closed two-sided star ideals](../../../../ideals-multipliers-and-extensions/ideal-quotient/closed-star-ideal.md)
- [Unital C*-algebra quotient](../../../../ideals-multipliers-and-extensions/ideal-quotient/unital-quotient-cstar-algebra.md)
- [Matrix trace](../../../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md)

## Proof depends on

None.

## Expansion

- The bounded product of the $N_n$ as a unital C*-algebra.
- The von Neumann algebra structure of the tracial quotient and normality of its trace.

## Sources

- S. Popa, *Independence properties in subalgebras of ultraproduct II$_1$ factors*, Journal of Functional Analysis **266** (2014), 5818–5846. Version read: [arXiv:1308.3982v3](https://arxiv.org/abs/1308.3982v3), §§1.1 and 1.6 (traces, quotient ideal, ultraproduct trace and constant family).
- Srivatsav Kunnawalkam Elayavalli, [50 Open Problems: Ultraproduct II$_1$ factors, v3](https://arxiv.org/abs/2511.20377v3), opening conventions and the definitions surrounding the problems (2026-08-25).
