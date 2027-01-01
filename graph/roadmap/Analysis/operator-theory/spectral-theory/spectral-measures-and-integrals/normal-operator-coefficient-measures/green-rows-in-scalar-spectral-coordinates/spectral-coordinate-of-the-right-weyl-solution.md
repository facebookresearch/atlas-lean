# Spectral coordinate of the right Weyl solution

In the regular-left-endpoint normalization $u_b(z)=c(z)+m_b(z)s(z)$, let $U$ be the scalar spectral transform with forward kernel $s$. For each $z\in\rho(A)$ one has

$$(Uu_b(z))(\lambda)=\frac{1}{\lambda-z}\quad\text{in }L^2(\mathbb R,d\mu).$$

There is no boundary-angle prefactor in this normalization.

## Depends on

- [Regular left basis and normalized right solution](regular-left-basis-and-normalized-right-solution.md)
- [The space $L^p$ of a measure](../../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Transform of a Green row and its quasi-derivative](transform-of-a-green-row-and-its-quasi-derivative.md): the regular boundary values of the two row transforms provide complementary traces, so one never divides by zero.
- [Regular left endpoint traces of a Green row](regular-left-endpoint-traces-of-a-green-row.md): the two row families converge in the physical space, so unitarity carries their endpoint limits to the spectral space.

## Expansion


The physical-space endpoint limits are supplied by the linked trace lemma. The remaining prerequisite is a ready proof of both interior transform identities (9.58). Apply unitarity to pass to the endpoint in spectral $L^2$; identify the limit using the pointwise initial values in (9.45). Cancel the value-trace factor when $\sin\alpha\ne0$, and use the quasi-derivative trace when $\sin\alpha=0$, so the factor being canceled is never zero.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=248), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.3, Corollary 9.16, (9.60) and proof, p. 236; (9.44)–(9.47), p. 234, and (9.54), p. 235.
