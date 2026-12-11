# Coordinate modulation generator and its spectral type

On complex $L^2(\mathbb R^3,dx)$ fix $j\in\{1,2,3\}$ and let $(U_j(t)\psi)(x)=e^{-itx_j}\psi(x)$. With $U_j(t)=e^{-itQ_j}$, its self-adjoint generator is multiplication by $x_j$ on $\{\psi\in L^2:x_j\psi\in L^2\}$. The restriction to the Schwartz space is essentially self-adjoint. Its closure has spectrum $\mathbb R$, purely absolutely continuous with respect to Lebesgue measure on the spectral line.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Projection-valued measures on a Hilbert space](../../spectral-theory/projection-valued-measures.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-integration-against-a-pvm.md): for coordinate multiplication the spectral projection of $B$ is multiplication by $\mathbf1_{\{x_j\in B\}}$. Every nonempty open interval yields a nonzero projection: use a bounded box whose $j$th coordinate lies in the interval.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the modulus of $(e^{-itx_j}-1)/t$ is at most $|x_j|$, giving the generator limit in the Hilbert norm for $x_j\psi\in L^2$.
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md): in the transverse coordinate decomposition from p. 207, the scalar spectral mass of $B$ is $\int_{x_j\in B}|\psi(x)|^2 dx$. Integrating in the other two coordinates gives a Lebesgue density.

## Expansion

Attach Corollary 5.4, p. 148: a dense invariant subspace contained in the generator domain is a core. Here modulation preserves the Schwartz space, and (8.2) computes the generator there.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=219), 2nd ed., AMS Graduate Studies in Mathematics 157, §8.1, (8.1)–(8.2) and the spectral-type argument following them, p. 207; multiplication domain in §2.4, (2.74), p. 83; the invariant-core criterion is Corollary 5.4, p. 148.
