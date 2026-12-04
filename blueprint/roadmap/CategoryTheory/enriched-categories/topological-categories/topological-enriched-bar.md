# The two-sided bar of topological diagrams

Let $\mathcal C$ be a $u$-small category enriched in $\mathsf{CG}_u$. Let $P:\mathcal C^{\mathrm{op}}\to\mathsf{CG}_u$ and $Q:\mathcal C\to\mathsf{CG}_u$ be continuous enriched functors. Their two-sided simplicial bar has degree $n$ object

$$
B_n(P,\mathcal C,Q)=
\coprod_{x_0,\ldots,x_n}
Q(x_0)\times_k\mathcal C(x_0,x_1)\times_k\cdots
\times_k\mathcal C(x_{n-1},x_n)\times_k P(x_n).
$$

The zeroth face applies the $Q$-action, the last face applies the $P$-action, inner faces compose adjacent arrows, and degeneracies insert identities. Its realized bar is $B(P,\mathcal C,Q)=|B_\bullet(P,\mathcal C,Q)|_k$.

## Proof sketch

Continuous enriched actions, composition and units define each operator on each coproduct summand. The action laws, associativity and unit laws give all simplicial identities. The k-product and colimit constructions prove continuity of the assembled maps. This construction requires no claim that its realization is already a derived colimit for arbitrary raw diagrams.

## Depends on

- [Compactly generated enriched category](compactly-generated-enriched-category.md)
- [Compactly generated simplicial realization](../../../Topology/compactness/compactly-generated-spaces/compactly-generated-simplicial-realization.md)

## Proof depends on

- [Compactly generated product preserves colimits](../../../Topology/compactness/compactly-generated-spaces/compactly-generated-product-preserves-colimits.md)

## Sources

- J. P. May, Classifying spaces and fibrations, Memoirs of the American Mathematical Society 1, no. 155 (1975). — [checked source](https://www.math.uchicago.edu/~may/PAPERS/Classifying.pdf), Section 12, pp. 68–70, right/left object graphs and their categorical two-sided bar.
