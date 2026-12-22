# The depth bound for equal-trace components

Let $n=2^\ell m>1$ with $m$ odd. For $z\in\mathbb F_{2^n}$ let $T_n(z)=\sum_{i=0}^{n-1}z^{2^i}$. If $\alpha$ has minimal polynomial $f=X^n+a_{n-1}X^{n-1}+\cdots+a_1X+1$ of degree $n$ over $\mathbb F_2$, then

$$a_{n-1}=T_n(\alpha),\qquad a_1=T_n(\alpha^{-1}).$$

On the projective line, let $A_n$ consist of $0$, $\infty$, and the nonzero elements $z$ for which $T_n(z)=T_n(z^{-1})$. A component of the $\vartheta$-graph meeting $A_n$ lies in $A_n$. Its cycle vertices are roots of reversed trees of depth $\ell+2$. Thus the equal-coefficient types single out the components in which the construction uses this depth bound.

## Depends on

- [Four types of binary irreducible polynomials](two-coefficient-types.md)
- [Pulling a root back under the reciprocal-sum map](preimages-and-roots.md)
- [The Galois field with pⁿ elements](../../../finite-field-existence.md)
- [Functional graphs: transient depth, cycles and canonical cycle representatives](../../../../../GraphTheory/directed-graphs/functional-graphs/functional-graph-transient-depth-and-cycles.md)
- [Field theory reading route](../../../../extensions-and-closure/field-theory-reading-route.md), §4 and the norm/trace item of §5, for Frobenius conjugates and the trace.
- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md), for the exponent of 2 in the degree.

## Proof depends on

- [Polynomial evaluation commutes with the Frobenius power](../../aeval-pow-card-eq-pow-card.md)
- [Field theory reading route](../../../../extensions-and-closure/field-theory-reading-route.md)
- [Functional graphs: transient depth, cycles and canonical cycle representatives](../../../../../GraphTheory/directed-graphs/functional-graphs/functional-graph-transient-depth-and-cycles.md)

## Expansion

The sum of the Frobenius conjugates gives the subleading coefficient; using the reciprocal roots gives the linear coefficient because the constant term is one. The generic decomposition of a finite functional graph does not give the specific tree depth: its proof requires the structure of this reciprocal-sum map recalled in §2.

## Sources

- The trace identities are given in S. Ugolini, [*Sequences of binary irreducible polynomials*](https://arxiv.org/pdf/1204.6692v2), arXiv:1204.6692v2 (1 September 2012), §2, p. 2. The component and depth statements are recalled there from [Ugo12], not proved by general finite-graph periodicity. Published in *Discrete Mathematics* 313 (2013), 2656–2662.
