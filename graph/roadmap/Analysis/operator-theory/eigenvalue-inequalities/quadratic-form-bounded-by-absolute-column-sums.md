# For a bounded self-adjoint operator on a separable Hilbert space, the quadratic form is bounded by the absolute column sums of its matrix

Let $H$ be a separable complex Hilbert space, with inner product linear in the second entry, let $(e_k)_{k\in I}$ be an orthonormal basis of $H$ indexed by a countable set $I$ (finite or empty allowed), and let $K$ be a bounded self-adjoint operator on $H$. Write $K_{jk}=\langle e_j,Ke_k\rangle$ and let $d_k=\sum_{j\in I}|K_{jk}|\in[0,\infty]$ be the absolute column sums. Since $K=K^*$, one has $K_{jk}=\overline{K_{kj}}$, so the absolute row sums $\sum_{k}|K_{jk}|$ are the same numbers $d_j$.

**Lemma.** For every $v\in H$,

$$
|\langle v,Kv\rangle|\le\sum_{k\in I}d_k\,|\langle e_k,v\rangle|^2,
$$

where the right side is a sum in $[0,\infty]$ with the convention $0\cdot\infty=0$; the bound is empty when the right side is infinite.

## Depends on

- [Adjoint of a bounded operator between Hilbert spaces](../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md), for self-adjointness and $K_{jk}=\overline{K_{kj}}$.
- [Orthonormal family](../../hilbert-spaces/separable-hilbert-spaces/orthonormal-family.md)
- [A separable Hilbert space admits a countable Hilbert basis](../../hilbert-spaces/separable-hilbert-spaces/exists-countable-hilbert-basis.md)

## Proof depends on

- [Parseval’s identity for a Hilbert basis](../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md), for writing $\langle v,Kv\rangle$ as a sum over the basis.
- [Expansion in a Hilbert basis](../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/hilbert-basis-expansion.md), for the norm-convergent expansion $v=\sum_k\langle e_k,v\rangle e_k$.
- [Bounded linear operator between normed spaces, and its operator norm](../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md), for the bound $\|Kx\|\le\|K\|\,\|x\|$, which makes $K$ continuous.
- A continuous linear map carries a convergent sum to the sum of the images (plain text).
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md) and [Counting-measure integrals are unordered sums](../../../MeasureTheory/integration/bochner-integration-and-integrability/nonnegative-integration-against-counting-measure/counting-measure-integrals-are-unordered-sums.md), with counting measure on the countable index set, for summing a nonnegative double series in either order.
- The inequality $ab\le(a^2+b^2)/2$ for $a,b\ge0$ (plain text).

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
