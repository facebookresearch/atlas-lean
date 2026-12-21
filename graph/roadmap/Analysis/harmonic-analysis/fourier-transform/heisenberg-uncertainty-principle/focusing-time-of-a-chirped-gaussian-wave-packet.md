# When a chirped Gaussian attains minimum Fourier uncertainty

Let $a>0$, $b\in\mathbb R$, and take the unit vector

$$
\psi_0(x)=(a/\pi)^{1/4}\exp[-(a+ib)x^2/2]
$$

on the real line. Evolve it by the free group $\psi_t=e^{it\partial_x^2}\psi_0$. Write $V_x(t)$ for the variance of the spatial density $|\psi_t(x)|^2$ and $V_p(t)$ for the variance of the unitary angular-frequency Fourier density $|\widehat\psi_t(p)|^2$, where $\widehat f(p)=(2\pi)^{-1/2}\int_{\mathbb R}e^{-ipx}f(x)\,dx$ on integrable $f$, extended to $L^2$ by continuity. Put $c=a^2+b^2$. Then

$$
 V_x(t)=\frac{(1-2bt)^2+4a^2t^2}{2a},\qquad V_p(t)=\frac{c}{2a}.
$$

There is exactly one time $t_*=b/(2c)$ at which the uncertainty product $\sqrt{V_x(t)V_p(t)}$ takes its minimum value $1/2$. It is also the unique time of minimum position variance, $V_x(t_*)=a/(2c)$. In fact

$$
 V_x(t)V_p(t)=\tfrac14+\frac{c^2}{a^2}(t-t_*)^2.
$$

With the phase sign in the initial datum above, positive $b$ means that the packet first narrows in forward time; for negative $b$ its narrowest point is in the past.

## Depends on

- [Quadratic-phase formula for free evolution](../../../operator-theory/integral-and-multiplication/free-laplacian/quadratic-phase-formula-for-free-evolution.md), for the free group $e^{it\partial_x^2}=e^{-itH_0}$ with $H_0=-\partial_x^2$.
- [Plancherel inner-product identity on $L^2$](../../time-frequency-representations/plancherel-inner-product-identity.md), for the $L^2$ Fourier transform; in terms of that page's $\mathcal F$, the transform used here is $\widehat f(p)=(2\pi)^{-1/2}(\mathcal Ff)(p/(2\pi))$.

## Proof depends on

- [Quadratic-phase formula for free evolution](../../../operator-theory/integral-and-multiplication/free-laplacian/quadratic-phase-formula-for-free-evolution.md)
- [Fourier transform of a Gaussian on a real inner product space](../../time-frequency-representations/gaussian-fourier-transform.md)
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)

## Related topics

- [Heisenberg's uncertainty principle about the mean position](heisenberg-uncertainty-centered.md): the general lower bound for the uncertainty product.
- [Minimum uncertainty and free spreading of a Gaussian packet](../../../../Physics/quantum-theory-and-statistics/uncertainty-and-exchange/minimum-uncertainty-and-free-gaussian-spreading.md): treats the initially unchirped packet, with the time origin at minimum width.

## Expansion

A good expansion links:

- the mean and variance of a probability density on $\mathbb R$ with finite second moment (a definition page);
- the Fourier transform of a Gaussian with complex quadratic coefficient of positive real part, $e^{-wx^2/2}$ with $\operatorname{Re}w>0$ (Teschl, §7.1, Lemma 7.3, (7.8), printed pp. 188–189);
- [Fourier inversion formula](../fourier-inv-fourier-eq.md), in the unitary angular-frequency convention used here, for a function in $L^1\cap L^2$ whose transform is integrable;
- the variance $1/(2h)$ of the normalized density proportional to $e^{-hx^2}$, $h>0$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=200), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §7.4, (7.38), printed p. 199, for the free evolution as the Fourier multiplier $e^{-itp^2}$.

- M. Ozawa, *Realization of measurement and the standard quantum limit*, in *Squeezed and Nonclassical Light* (1989), §2.1, (9), (12), (15)–(18); arXiv:1505.01083v1, pp. 2–3. In units $ℏ=1$ and mass $1/2$, with zero initial means, the real part of the initial width is $a=ω/(2|μ-ν|^2)$ and its imaginary part is $b=2ξa$ in Ozawa’s notation. The position variance, its unique focusing time and value, the minimum uncertainty product and the direction of narrowing follow in these variables.

The formulas here use this choice of units and width convention.
