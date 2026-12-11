# Point evaluation is not a closable quadratic form

For every $c\in[0,1]$, the nonnegative form $q_c(f)=|f(c)|^2$ on the continuous representatives in complex $L^2(0,1)$ is not closable. Here closability would require that any form-norm Cauchy sequence converging to zero in $L^2$ also converge to zero in the form norm. Consequently $q_c$ on this domain is not the quadratic form of a densely defined nonnegative operator on $L^2(0,1)$. For such an operator $A$, nonnegativity means $\langle u,Au\rangle\ge0$ for every $u\in D(A)$.

## Depends on

- [Point-evaluation form on continuous representatives](point-evaluation-form-on-continuous-representatives.md)
- [Complete uniform space](../../../../../Topology/uniform-spaces/complete-space.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

- [Well-defined evaluation on the continuous domain](well-defined-evaluation-on-the-continuous-domain.md)
- [Shrinking tents in the two norms](shrinking-tents-in-the-two-norms.md): the form-norm differences tend to zero although the form norms of the individual terms do not.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the estimate (2.48) uses the Cauchy–Schwarz inequality in the shifted form inner product and the ambient Hilbert space.

## Expansion

Attach the operator-form implication from (2.47)–(2.49), p. 77: a sequence Cauchy for the norm of a nonnegative operator form that goes to zero in the Hilbert norm also goes to zero in that form norm.

## Related topics

- [Closable symmetric form](../../../../../Probability/markov-chains/dirichlet-forms/is-closable.md): the restriction to real functions already supplies the same witness for the real symmetric-form criterion.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=93), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.3, p. 80, sequential definition before the example; p. 81, conclusion of the example and paragraph before Theorem 2.14; operator-form closability argument (2.47)–(2.49), p. 77.
