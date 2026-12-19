# Local interval mass controls finite-window Fourier extension

Let $\mu$ be a locally finite positive Borel measure on $\mathbb R$. For $T>0$, define the Fourier extension $E_T f(t)=\int e^{-itx}f(x)\,d\mu(x)$, initially for compactly supported $L^2(\mu)$ functions. The target space is $L^2([-T,T],dt/(2T))$. Set

$$
 M_T=\sup_{a\in\mathbb R}\mu([a,a+1/T]).
$$

The map extends boundedly on all of $L^2(\mu)$ exactly when $M_T<\infty$. Its squared norm satisfies

$$
 \cos^2(1/2)M_T\ \le\ \|E_T\|^2\ \le\ 12M_T.
$$

If $\mu$ is finite, its large-window limit is exact:

$$
 \lim_{T\to\infty}\|E_T\|^2=\sup_{x\in\mathbb R}\mu(\{x\}).
$$

In fact the Gram operators $E_T^*E_T$ converge in Hilbert–Schmidt norm to multiplication by $x\mapsto\mu(\{x\})$. The large-window statement concerns a supremum over input functions, not the Fourier mean of just the single measure $\mu$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Operators determined by square-integrable kernels](../../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md)

## Proof depends on

- [Fourier eq integral](fourier-eq-integral.md)
- [Schur test](../../../../MeasureTheory/not-yet-classified/lintegral-lintegral-mul-sq-le-of-kernel.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=162), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.2, Theorem 5.5, (5.13)–(5.14), printed pp. 150–151, for the Fourier convention and for the time average of the Fourier transform of a single measure, the Fourier mean that the last sentence of the statement contrasts with. The main result is derived here.

## Expansion

A good expansion links:

- The Fourier integral of the triangle function: $\int_{\mathbb R}(1-|t|/(2T))_+e^{-itu}\,dt=2\sin^2(Tu)/(Tu^2)$ for $u\ne0$, and $2T$ for $u=0$.
- The local-mass row bound: $\sup_x\int\sin^2(T(x-y))/(T(x-y))^2\,d\mu(y)\le6M_T$, the integrand being $1$ on the diagonal.
- For finite $\mu$, the Gram operator $E_T^*E_T$ is the integral operator on $L^2(\mu)$ with kernel $\sin(T(x-y))/(T(x-y))$, equal to $1$ on the diagonal.
- The identity $\|A^*A\|=\|A\|^2$ for a bounded operator $A$ between Hilbert spaces.
- The unique bounded extension of a bounded linear map from a dense subspace of a normed space into a Banach space, with the same norm.
- The norm of multiplication by $x\mapsto\mu(\{x\})$ on $L^2(\mu)$ equals $\sup_x\mu(\{x\})$.
