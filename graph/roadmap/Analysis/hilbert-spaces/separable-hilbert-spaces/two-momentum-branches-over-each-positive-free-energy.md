# Two momentum branches over each positive free energy

On complex $L^2(\mathbb R,dx)$ let $H_0=-d^2/dx^2$ with domain $H^2(\mathbb R)$. Let $\widehat f$ denote the unitary Fourier transform in angular frequency, with negative sign in the forward phase. Put $d\nu(E)=dE/(2\sqrt E)$ on $(0,\infty)$. A spectral representation for $H_0$ is the unitary map

$$U:L^2(\mathbb R)\longrightarrow L^2((0,\infty),\nu)\oplus L^2((0,\infty),\nu),\qquad (Uf)(E)=\big(\widehat f(-\sqrt E),\widehat f(+\sqrt E)\big).$$

In these coordinates $H_0$ multiplies both components by $E$, on the domain of pairs for which the two energy-weighted components again belong to $L^2(\nu)$. The components are classes of functions of energy, not evaluations at points of an arbitrarily chosen $L^2$ representative. No coordinate at the single energy $E=0$ is required.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the two target components have separate square-integrable norms with the same energy measure; the squared norm of their pair is the sum.
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../operator-theory/spectral-theory/separable-unbounded-spectral-multiplication.md): the intertwining includes the domain of the unbounded operator. Here the multiplication coordinates are explicit; one need not normalize the model measure to be finite.

## Proof depends on

- [Fourier realization of the negative Laplacian](../../operator-theory/integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md): in momentum space the free operator is multiplication by $p^2$ on its maximal domain.
- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): use the unitary angular-frequency convention: relative to the linked $2\pi$-phase transform it is $(2\pi)^{-1/2}\mathcal Ff(p/(2\pi))$ in dimension one.
- [Change of variables in the Lebesgue integral on the line](../../real-functions/integration/change-of-variables-on-an-interval.md): on each open half-line the inverse map $E\mapsto\pm\sqrt E$ has absolute derivative $1/(2\sqrt E)$. The two changes of variables account for the two copies, not an extra factor of two within either one.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=243), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.3, opening worked example, (9.37)–(9.38), p. 231. We use the unitary Fourier convention in §7.1, Theorem 7.5, Lemma 7.6 and (7.12), p. 190, for both components.
