# Extremal Floquet growth at fixed potential mass

Let $q$ be a nonnegative real $L$-periodic locally integrable potential with fixed mass $M=\int_0^L q(x)\,dx>0$, where $L>0$. Solutions of $y''=q y$ are taken with $y$ and $y'$ locally absolutely continuous and the equation holding almost everywhere; this extends the monodromy matrix from continuous to integrable coefficients. Let $A_q$ advance the Cauchy data $(y,y')$ of $y''=q y$ through one period, that is, map $(y(0),y'(0))$ to $(y(L),y'(L))$. Write $D(q)=\operatorname{tr}A_q$ for the **full trace** and $\gamma(q)=L^{-1}\log\rho(A_q)$ for the growing Floquet exponent per unit length, where $\rho(A_q)$ is the spectral radius. Its exact range over these potentials, for fixed $L$ and $M$, is

$$\left(\frac{1}{L}\operatorname{arcosh}(1+LM/2),\ \sqrt{M/L}\right].$$

Only the constant potential $q=M/L$ almost everywhere attains the upper endpoint; the lower endpoint is an infimum, not attained by any such integrable density. The following estimates describe how sequences approach both ends. On the length-$L$ circle $\mathbb R/L\mathbb Z$ put $d(x,y)=\min_{k\in\mathbb Z}|x-y+kL|$, let $\mu$ be the measure $d\mu=q\,dx$ on the circle, and

$$I(\mu)=\int\!\int d(x,y)(L-d(x,y))\,d\mu(x)\,d\mu(y).$$

Then

$$\frac{I(\mu)}2\ \le\ D(q)-(2+LM)\ \le\ \frac{e^{LM}-1-LM}{(LM)^2}\,I(\mu).$$

Weak convergence of finite measures on the circle means convergence of the integrals of every continuous function on the circle. A sequence $(q_n)$ of such potentials, with the same $L$ and $M$, is minimizing, that is, $\gamma(q_n)$ tends to the lower endpoint, if and only if there exist centers $a_n\in\mathbb R$ such that the translated measures $q_n(x+a_n)dx$ converge weakly to $M\delta_0$ on the circle. It is maximizing, that is, $\gamma(q_n)\to\sqrt{M/L}$, if and only if $q_n(x)dx$ converges weakly to $(M/L)dx$, with no translation needed. No uniform height bound is imposed. At the upper end one has the exact defect identity

$$\frac{M}{L}-\gamma(q)^2=\frac1L\int_0^L |p(x)-\gamma(q)|^2\,dx,$$

where $p=y'/y$ for a strictly positive solution $y$ of $y''=qy$ with $y(x+L)=e^{L\gamma(q)}y(x)$ for every real $x$; such a solution exists and is unique up to a positive factor. The shape criteria refer to weak convergence of **measures**, not $L^1$ convergence of the densities.

## Depends on

- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../harmonic-analysis/fourier-series/fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)

## Proof depends on

- [Variation of constants for time-varying linear systems](../linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../../harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md)

## Expansion

A good expansion links:

- a page on existence and uniqueness of locally absolutely continuous solutions of $y''=qy$ with $q$ locally integrable, through the integral equation built on [variation of constants](../linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md) (Teschl, §9.1, Theorem 9.1, for the setting);
- a page showing that the [monodromy matrix](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md) has determinant one and that a trace above $2$ gives $D(q)=2\cosh(L\gamma(q))$, next to [stability of Hill's equation from its discriminant](stability-of-hill-s-equation-from-its-discriminant.md);
- a page for the series of $D(q)$ over the products of arc lengths cut out on the circle by $k$ points, integrated against $\mu^{\otimes k}$, using [Tonelli's theorem](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md);
- a page for the two-sided bound on $D(q)-(2+LM)$ in terms of $I(\mu)$;
- a page for the positive Floquet solution and the defect identity, with equality only for the constant potential;
- a page showing that $\gamma$ is continuous under weak convergence of the potential measures at fixed $L$ and $M$;
- a page for the exact range of $\gamma$ and the concentrating potentials that approach the lower endpoint;
- a page for the criterion for minimizing sequences, by concentration at translated centers;
- a page for the criterion for maximizing sequences, using the [Cauchy–Schwarz inequality](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md) and [Fejér's theorem](../../harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=230), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §9.1, Theorem 9.1, printed pp. 218–219, for the setting: Sturm–Liouville equations with locally integrable coefficients and locally absolutely continuous solutions. The main result is derived here.
