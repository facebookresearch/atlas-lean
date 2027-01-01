# Strict packing by normalized signs

Let $n,k\ge1$ be integers and $\gamma>0$ a real number. Write $\log$ for the
natural logarithm. If

$$
n\ge\frac{4\log k}{\gamma^2},
$$

there is an indexed family $v_1,\ldots,v_k\in\mathbb R^n$ of Euclidean unit
vectors, each coordinate equal to $1/\sqrt n$ or $-1/\sqrt n$, such that

$$
|\langle v_a,v_b\rangle|\lt\gamma\qquad(1\le a,b\le k,\ a\ne b).
$$

This includes equality in the dimension bound. In particular one can take
$k=\lfloor\exp(n\gamma^2/4)\rfloor$, rounding down to an integer.

For $k=1$ there is no pair to test. When $0\lt\gamma\le1$, vectors at distinct
indices can be neither equal nor opposite. When $\gamma>1$, repetitions are
allowed.

## Depends on

- [Real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Correlation tail for independent sign vectors](correlation-tail-for-independent-sign-vectors.md)
- [Uniform measure on a finite product](../../../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-measure-on-a-finite-product.md)
- [Number of fixed-cardinality subsets](../../../../../../SetTheory/finite-sets/card-powerset-card.md) for unordered pairs
- [Subadditivity of a measure](../../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md) for the finite union of failure events

## Expansion

Count pairs of indices rather than ordered pairs of vectors. Keep the strict
inner-product bound at the threshold dimension.

## Related topics

- [Exponential superposition capacity of almost-orthogonal frames](../../../../transformers-and-language-models/mechanistic-interpretability/exponential-superposition-capacity-via-jl.md) uses the Johnson–Lindenstrauss lemma with an unspecified constant. Here the exponent has coefficient $1/4$ and all coordinates have prescribed magnitude.

## Sources

The strict bound with factor $4$ and the normalized sign construction are
derived here. The following credit concerns the weaker estimate only.

- G. Weisz, P. Amortila and Cs. Szepesvári, "Exponential Lower Bounds for Planning in MDPs With Linearly-Realizable Optimal Action-Value Functions", Algorithmic Learning Theory (ALT 2021), PMLR 132:1237–1264; numbers from arXiv:2010.01374v2, <https://arxiv.org/abs/2010.01374v2>, Lemma 12, with the hypothesis $n\ge8\log k/\gamma^2$ and the bound $\le\gamma$ (not read; unverified).
