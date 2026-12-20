# Coordinate modulation generator and its spectral type

On complex $L^2(\mathbb R^3,dx)$ fix $j\in\{1,2,3\}$ and let $(U_j(t)\psi)(x)=e^{-itx_j}\psi(x)$. With $U_j(t)=e^{-itQ_j}$, its self-adjoint generator is multiplication by $x_j$ on $\{\psi\in L^2:x_j\psi\in L^2\}$. The restriction to the Schwartz space is essentially self-adjoint. Its closure has spectrum $\mathbb R$, purely absolutely continuous with respect to Lebesgue measure on the spectral line.

## Depends on

- [Infinitesimal generator of a one-parameter unitary group](../../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/generator-of-a-one-parameter-unitary-group.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Projection-valued measures on a Hilbert space](../../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)

## Proof depends on

- [Invariant dense subspaces are cores for a unitary group generator](../../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/invariant-dense-subspace-is-a-generator-core.md): coordinate modulation leaves $\mathcal S(\mathbb R^3)$ invariant.
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): for coordinate multiplication the spectral projection of $B$ is multiplication by $\mathbf1_{\{x_j\in B\}}$. Every nonempty open interval yields a nonzero projection: use a bounded box whose $j$th coordinate lies in the interval.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): For $t\ne0$, the squared pointwise error between $i(e^{-itx_j}-1)\psi/t$ and $x_j\psi$ is bounded by $4|x_j\psi|^2\in L^1$ on the stated domain and tends to zero. Thus (8.2) holds in the $L^2$ norm.
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): Teschl decomposes the transverse $L^2(\mathbb R^2)$ variables in an orthonormal basis: on each summand $Q_j$ is multiplication by the independent variable on $L^2(\mathbb R,ds)$. An equivalent direct check is that the scalar spectral measure of $\psi$ has density $s\mapsto\int_{\mathbb R^2}|\psi(s,x_\perp)|^2\,dx_\perp$, writing the $j$th coordinate first.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=219), 2nd ed., AMS Graduate Studies in Mathematics 157, §8.1, (8.1)–(8.2) and the spectral-type argument following them, p. 207; multiplication domain in §2.4, (2.74), p. 83; the invariant-core criterion is Corollary 5.4, p. 148.
