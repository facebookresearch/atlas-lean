# Dihedral ambiguity of binary Poisson traces on two rays

Identify the unit circle with $\mathbb R/(2\pi\mathbb Z)$, with normalized arclength $d\ell(t)=dt/(2\pi)$. For a measurable set $E$ on the circle write

$$
u_E(r,\phi)=\int \frac{1-r^2}{1-2r\cos(t-\phi)+r^2}\,\mathbf 1_E(t)\,d\ell(t).
$$

Fix a real angle $\alpha$. The data are the two labeled traces of this one fixed set at angles $0$ and $\alpha$ for $0\lt r\lt 1$. The angular origin, orientation and second direction are known. Identify sets that agree almost everywhere.

Let $S(t)=-t$ and $R(t)=t+2\alpha$. Two measurable sets $E,F$ give identical data if and only if their indicator difference $h=\mathbf 1_E-\mathbf 1_F$ satisfies

$$
h(St)=-h(t),\qquad h(Rt)=h(t)\qquad\text{for almost every }t.
$$

If $\alpha/\pi$ is irrational, the traces determine $E$ uniquely. If $\alpha/\pi=p/q$ in lowest terms with $q\ge 1$, almost every orbit under $R$ and $S$ consists of two disjoint rotation classes of $q$ points each, those of $t$ and $St$.

In the rational case all sets with the same traces as $E$ are obtained as follows, up to null sets. Choose any measurable union of orbits on which $E$ contains one whole rotation class and none of the other. Interchange the occupied and empty classes on those orbits and leave all other orbits unchanged. For $q=1$ this allows swaps within reflection pairs. The empty and full circles admit no change.

## Depends on

- [Poisson integral](../poisson-integral-formula-on-a-disc/poisson-integral.md)

## Proof depends on

- [Bilateral geometric series for the Poisson kernel](../../harmonic-analysis/fourier-series/summability-kernels/poisson-kernel/has-sum-poisson-kernel-circle.md)
- [Uniform convergence of the Abel means of an integrable circle function](../../harmonic-analysis/fourier-series/summability-kernels/poisson-kernel/uniformly-convergent-abel-fourier.md)
- [Uniqueness of Fourier coefficients in L²](../../harmonic-analysis/fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/eq-zero-of-fourier-coeff-eq-zero-lp.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §6.4, (6.4.9)–(6.4.10), printed p. 227, and (6.4.12)–(6.4.14), printed pp. 228–229 (not read; unverified), for the disk harmonic expansion and Poisson formula.
- The classification of sets with identical traces is derived here.
