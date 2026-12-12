# The diagonal is functional at tile-labelled points in the SZAE construction

In a model of the [SZAE tiling sentence](bounded-fragment-tiling-sentence.md), let $a$ be a tile-labelled point and $D$ the diagonal relation. If $D(a,b)$ and $D(a,c)$, then $b=c$.

**Proof idea.** The source argues by contradiction. The two outgoing diagonal edges have the same colour $i\in\{0,1\}$, because $D$ is split between $D_0,D_1$ and at most one colour leaves $a$. In the case $b\ne c$, the alternation condition precludes a $D_i$-edge between $b$ and $c$. The auxiliary relation $E_i$ relates $b$ to $a$ and $a$ to $c$, but not $b$ to $c$, contrary to the condition equating two $E_i$-steps to one. This is the functionality argument for the diagonal, not an injectivity condition on the grid coordinates.

## Depends on

- [The tiling sentence and its SZAE square condition](bounded-fragment-tiling-sentence.md)

## Proof depends on

- [Composition and converse of binary relations](../../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/calculus-of-relations/calculus-of-relations.md)

## Sources

- P. Pareti, G. Konstantinidis and F. Mogavero, [*Satisfiability and containment of recursive SHACL*](https://doi.org/10.1016/j.websem.2022.100721), *Journal of Web Semantics* 74 (2022), 100721. [arXiv:2108.13063v2](https://arxiv.org/pdf/2108.13063v2#page=41), §7.2, proof of Theorem 14, SZAE case, p. 41, paragraph following the four conditions on the auxiliary relations.
