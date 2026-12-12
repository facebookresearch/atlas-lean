# An arithmetical upper bound for existential real arithmetic with sine

Every decision problem polynomial-time many-one reducible to truth of existential sentences over $(\mathbb R,+,\times,<,=,0,1,\sin)$ belongs to $\Sigma^0_3$:

$$
\exists\mathbb R_{\sin}\;\subseteq\;\Sigma^0_3.
$$

Here the inputs are finite encodings. Membership in $\Sigma^0_3$ means that acceptance can be expressed with an existential, a universal and an existential block of number quantifiers over a computable relation. Equality atoms are allowed; the conclusion is an upper bound, not completeness at the third level.

## Depends on

- [Existential real arithmetic with additional functions](extended-existential-real-arithmetic.md)
- [The arithmetical class $\Sigma_n$](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

Theorem 7 uses the effective continuity of the term functions and compactness of closed bounded balls in finite-dimensional real space. For Theorem 9 the added function is sine, which is effectively continuous.

- [Effective continuity by rational interval enclosures](effective-continuity.md)
- [A quartic equation for an existential real formula](quartic-equation-normal-form.md)
- [Strict existential real arithmetic has enumerable rational solutions](strict-rational-solutions.md)
- [Heine–Borel: closed bounded sets in Euclidean space are compact](../../../../../Topology/metric-spaces/heine-borel.md)
- [Compactness and sequential compactness in metric spaces](../../../../../Topology/topological-spaces/compact-iff-sequentially-compact.md)
- [Closure under computable precomposition](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/comp-closure.md)

## Sources

- T. Hankala, M. Hannula, J. Kontinen and J. Virtema, [Complexity of Neural Network Training and ETR: Extensions with Effectively Continuous Functions](https://ojs.aaai.org/index.php/AAAI/article/download/29118/30114), AAAI 2024, p. 12280, Theorem 9 (upper inclusion); effective continuity of the trigonometric functions after Definition 1 and Theorem 7, especially the bounded rational approximations in (2).
