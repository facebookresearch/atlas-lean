# Two momentum branches over each positive free energy

On complex $L^2(\mathbb R,dx)$ let $H_0=-d^2/dx^2$ with domain $H^2(\mathbb R)$. Let $\widehat f$ denote the unitary Fourier transform in angular frequency, with negative sign in the forward phase. Put $d\nu(E)=dE/(2\sqrt E)$ on $(0,\infty)$. A spectral representation for $H_0$ is the unitary map

$$U:L^2(\mathbb R)\longrightarrow L^2((0,\infty),\nu)\oplus L^2((0,\infty),\nu),\qquad (Uf)(E)=\big(\widehat f(-\sqrt E),\widehat f(+\sqrt E)\big).$$

In these coordinates $H_0$ multiplies both components by $E$, on the domain of pairs for which the two energy-weighted components again belong to $L^2(\nu)$. The components are classes of functions of energy, not evaluations at points of an arbitrarily chosen $L^2$ representative. No coordinate at the single energy $E=0$ is required.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): each component is an equivalence class modulo $\nu$-null sets.
- [Inner product on a finite ℓ² product of inner product spaces](../../../hilbert-spaces/hilbert-direct-sum-finite.md): the squared norm of the output pair is the sum of the two squared $L^2(\nu)$ norms.
- [$L^2$ Fourier transforms as limits of integrals over balls](../../../harmonic-analysis/time-frequency-representations/l2-fourier-transforms-as-limits-of-integrals-over-balls.md): defines $\widehat f$. The angular-frequency transform and its inverse are mutually inverse isometries, with factor $(2\pi)^{-1/2}$ in dimension one and negative forward phase. The truncated integrals converge in norm, not necessarily at every momentum.
- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md): defines $H_0$ with domain $H^2(\mathbb R)$. In one dimension the Fourier-side multiplier is $p^2$ with domain $\{g:p^2g\in L^2(dp)\}$. On either branch $p^2=E$, giving the stated maximal domain in energy.

## Proof depends on

- [Change of variables in the Lebesgue integral on the line](../../../real-functions/integration/change-of-variables-on-an-interval.md): each map $E\mapsto\pm\sqrt E$ carries $dE/(2\sqrt E)$ to Lebesgue measure on its own open half-line. This preserves null sets in the pullbacks and gives the norm identity. Conversely, for a target pair $(a,b)$ set $g(p)=a(p^2)$ on $p<0$ and $g(p)=b(p^2)$ on $p>0$. The same substitutions give $g\in L^2(dp)$, and its inverse Fourier transform maps to $(a,b)$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=243), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.3, opening worked example, (9.37)–(9.38), p. 231. We use the unitary Fourier convention in §7.1, Theorem 7.5, Lemma 7.6 and (7.12), p. 190, for both components. For the domain and the momentum multiplier see [§7.3, (7.31)–(7.32), p. 198](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=210).
