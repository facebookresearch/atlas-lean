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

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the normalized target measure keeps the norm of a constant function independent of the observation time. Compact truncations approximate every $L^2(\mu)$ input; they are integrable against $\mu$ by Cauchy–Schwarz and local finiteness.

## Proof depends on

- [Fourier eq integral](fourier-eq-integral.md): test the angular Fourier integral on $f=\mathbf1_I/\sqrt{\mu(I)}$, where $I$ is an interval of length $1/T$ with positive mass. Removing the phase from its midpoint leaves phases within $1/2$ radian of zero when $|t|\le T$. Their real parts are at least $\cos(1/2)$, giving the lower bound after integration and taking the supremum. The zero measure is immediate. For an upper bound majorize the window indicator by twice the triangle $(1-|t|/(2T))_+$. The Fourier integral of that triangle divided by $2T$ is $\operatorname{sinc}^2(Tu)$ at frequency $u$, where $\operatorname{sinc}(v)=\sin(v)/v$ and $\operatorname{sinc}(0)=1$: the triangle is $(2T)^{-1}$ times the convolution of two indicators of $[-T,T]$. Fubini then bounds the squared output norm by $2\iint \operatorname{sinc}^2(T(x-y))|f(x)f(y)|\,d\mu(x)d\mu(y)$. This use of Fubini is on the initial integrable inputs.
- [Schur's test with a single row and column bound](../../../operator-theory/integral-and-multiplication/schur-test/norm-schur-inf-operator-le-of-le.md): the row and column argument for this integral is as follows. For each $x$, partition each half-line from $x$ into consecutive half-open intervals of length $1/T$, choosing endpoints to avoid double counting. Each carries at most $M_T$. The kernel is at most $1$ on each nearest cell, and at most $j^{-2}$ on the $j$th cell beyond it, $j\ge1$. Thus every row has integral at most $2M_T(1+\sum_{j\ge1}j^{-2})\le6M_T$, by integral comparison; symmetry gives the column bound. The inequality $2|f(x)f(y)|\le|f(x)|^2+|f(y)|^2$ now gives the claimed $12M_T$ estimate. Density gives a unique bounded extension if $M_T$ is finite; the interval tests rule one out otherwise.
- [Operators determined by square-integrable kernels](../../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md): for finite $\mu$ all $L^2$ inputs are integrable. Fubini in the normalized sharp window gives the Gram kernel $\operatorname{sinc}(T(x-y))$. It tends pointwise to $\mathbf1_{x=y}$ and is bounded by one. Since $\mu\otimes\mu$ is finite, convergence is in product $L^2$ by dominated convergence, hence in Hilbert–Schmidt norm and in operator norm. The diagonal-indicator kernel acts by $(Df)(x)=\mu(\{x\})f(x)$: the integral vanishes at every nonatomic point and uses just the singleton at an atom. Its norm is the supremum of the singleton masses, by the pointwise bound and testing normalized atom indicators (and it is zero when there are no atoms). Finally $\|E_T^*E_T\|=\|E_T\|^2$ yields the limit.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=162), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.2, Theorem 5.5, (5.13)–(5.14), printed pp. 150–151, for the Fourier convention and the scalar time-average formula proved by integration over frequency pairs. The local-mass estimates and the Hilbert–Schmidt and operator-norm limits for the whole extension operator are deductions here.
