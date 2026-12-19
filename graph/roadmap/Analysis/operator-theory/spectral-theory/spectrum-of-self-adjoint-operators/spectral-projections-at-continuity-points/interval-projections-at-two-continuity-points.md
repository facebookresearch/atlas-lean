# Interval projections at two continuity points

Suppose $A_n\to A$ in the strong resolvent sense and let $a<b$. Write $P_B(E)$ for the spectral projection of the self-adjoint operator $B$ on a real Borel set $E$. Assume $P_A(\{a\})=P_A(\{b\})=0$. With $Q_n$ the projection onto the Hilbert space of $A_n$ (the identity on a fixed common space), the open and closed interval projections have the same strong limit:

$$\operatorname{s-lim}_{n\to\infty}P_{A_n}((a,b))Q_n
=\operatorname{s-lim}_{n\to\infty}P_{A_n}([a,b])Q_n
=P_A((a,b))=P_A([a,b]).$$

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Strong resolvent convergence on subspaces](strong-resolvent-convergence-on-subspaces.md)
- [Projection-valued measures on a Hilbert space](../../spectral-measures-and-integrals/projection-valued-measures.md)
- [Strong operator convergence characterized by weak operator convergence](../../../bounded-operators/tendsto-apply-iff-tendsto-inner-and-tend.md): $\operatorname{s-lim}$ denotes the limit in the strong operator topology, $B_nx\to Bx$ for every $x\in H$.

## Proof depends on

- [Half-line projections at a continuity point](half-line-projections-at-a-continuity-point.md): subtract the closed lower half-line from the open upper one for the open interval; use the open lower and closed upper half-lines for the closed interval.
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): spectral integration of indicators respects these differences.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=194), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.6, interval subtraction between Lemma 6.39 and Corollary 6.40, (6.54), p. 182.
