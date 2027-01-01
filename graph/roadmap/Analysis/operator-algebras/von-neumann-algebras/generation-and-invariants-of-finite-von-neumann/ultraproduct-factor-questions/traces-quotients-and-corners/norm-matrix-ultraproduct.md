# Operator-norm ultraproduct of matrix algebras

Let $\mathcal U$ be a nonprincipal ultrafilter on the positive integers. Equip $M_n(\mathbb C)$ with the operator norm on the Euclidean space $\mathbb C^n$. Let $B$ be the algebra of sequences $x=(x_n)$ with $x_n\in M_n(\mathbb C)$ and $\sup_n\|x_n\|<\infty$, with coordinatewise operations and the supremum norm.

The **operator-norm matrix ultraproduct** is the C*-algebra quotient

$$
\mathbb M_{\mathcal U}=B/I_\infty,\qquad
I_\infty=\left\{x\in B:\lim_{n\to\mathcal U}\|x_n\|=0\right\}.
$$

Two sequences $x,y\in B$ represent the same element precisely when $\{n:\|x_n-y_n\|<\varepsilon\}\in\mathcal U$ for every $\varepsilon>0$. This test uses the operator norm, not a normalized trace.

## Depends on

- [Operator norm](../../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Bounded families of operators ($\ell^\infty$ membership)](../../../../../banach-spaces/sequence-spaces/membership-in-an-space/the-three-exponent-cases-for-a-family-of-vectors.md)
- [Ultrafilters](../../../../../../Order/filters/filter-bases/ultrafilters/ultrafilters.md)
- [Filter limits](../../../../../../Order/filters/filter-bases/the-preimage-criterion-for-filter-limits/the-preimage-criterion-for-filter-limits.md)
- [Closed two-sided star ideals](../../../../ideals-multipliers-and-extensions/ideal-quotient/closed-star-ideal.md)
- [Unital C*-algebra quotient](../../../../ideals-multipliers-and-extensions/ideal-quotient/unital-quotient-cstar-algebra.md)

## Proof depends on

None.

## Expansion

- The bounded product of the matrix algebras as a unital C*-algebra with the supremum norm.

## Sources

- Farah, Hart and Sherman, [Model theory of operator algebras III: elementary equivalence and II$_1$ factors](https://doi.org/10.1112/blms/bdu012), Bulletin of the London Mathematical Society 46 (2014), 609–628. Version read: [arXiv:1111.0998v1](https://arxiv.org/abs/1111.0998v1), Sections 2.2–2.3 for the two ultrapowers and theories, and Section 4 for amplification, fundamental groups and the CH comparison. The section numbers refer to that manuscript.
- Srivatsav Kunnawalkam Elayavalli, [50 Open Problems: Ultraproduct II$_1$ factors, v3](https://arxiv.org/abs/2511.20377v3), opening conventions and the definitions surrounding the problems (2026-08-25).
