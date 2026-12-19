# Half-line projections at a continuity point

Let $A_n\to A$ in the strong resolvent sense. Write $P_B(E)$ for the spectral projection of $B$ on a Borel set $E\subseteq\mathbb R$. For $A_n$ acting on $H_n$, $P_{A_n}(E)$ denotes its projection in $H_n$; the factor $Q_n$ in the display extends it to $H$. If $\lambda\in\mathbb R$ satisfies $P_A(\{\lambda\})=0$, then

$$\operatorname{s-lim}_{n\to\infty}P_{A_n}((-\infty,\lambda))Q_n
=\operatorname{s-lim}_{n\to\infty}P_{A_n}((-\infty,\lambda])Q_n
=P_A((-\infty,\lambda))=P_A((-\infty,\lambda]).$$

The condition is on the limiting spectral projection at $\lambda$; it does not require the approximating spectral projections at that point to vanish.

## Depends on

- [Strong resolvent convergence on subspaces](strong-resolvent-convergence-on-subspaces.md)
- [Projection-valued measures on a Hilbert space](../../spectral-measures-and-integrals/projection-valued-measures.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Strong operator convergence characterized by weak operator convergence](../../../bounded-operators/tendsto-apply-iff-tendsto-inner-and-tend.md): $\operatorname{s-lim}$ denotes the limit in the strong operator topology, $B_nx\to Bx$ for every $x\in H$.

## Proof depends on

- [Strong limits of bounded continuous functions of the operators](strong-limits-of-bounded-continuous-functions.md)
- [Portmanteau: lower bound on open sets](../../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/portmanteau-lower-bound-on-open-sets.md): apply the open-set bound to the normalized scalar spectral measures; their unnormalized masses converge since $Q_n x\to x$.
- [Portmanteau: upper bound on closed sets](../../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/portmanteau-upper-bound-on-closed-sets.md): the closed half-line gives the matching upper bound because the limit has no mass at the endpoint.
- [Strong operator convergence characterized by weak operator convergence](../../../bounded-operators/tendsto-apply-iff-tendsto-inner-and-tend.md): polarize the diagonal scalar limits to obtain weak convergence; for orthogonal projections the adjoint times the operator equals the projection itself.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=194), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.6, Lemma 6.39, (6.53) and proof, p. 182; §A.8, Lemma A.34 and its interval approximation, pp. 328–329; §3.1, weak and strong limits of orthogonal projections, p. 100, and (3.14)–(3.15), p. 101.
- Pinned Mathlib: [the probability-measure continuity-set implication](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Portmanteau.lean#L333-L340) supplies the normalized scalar step only; it is not the operator theorem.
