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
- [Mean and variance of a probability density on the real line](mean-and-variance-of-a-probability-density-on-the-real-line.md): for $V_x(t)$ and $V_p(t)$.

## Proof depends on

- [Quadratic-phase formula for free evolution](../../../operator-theory/integral-and-multiplication/free-laplacian/quadratic-phase-formula-for-free-evolution.md)
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)
- [Unitary angular-frequency Fourier transform of a Gaussian with complex coefficient](fourier-transform-of-a-gaussian-with-complex-coefficient-in-angular-frequency.md): for $\widehat\psi_0$, and, with coefficient $w_t$, for the transform of the explicit Gaussian that is identified with $\psi_t$.
- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md): after rescaling to the unitary convention, the $L^2$ transforms of $\psi_0$ and of that explicit Gaussian are their Fourier integrals.
- [Plancherel inner-product identity on $L^2$](../../time-frequency-representations/plancherel-inner-product-identity.md): the transform preserves norms, so it is injective on $L^2$, which identifies $\psi_t$ with the explicit Gaussian, and $\|\psi_t\|=\|\widehat\psi_t\|=1$.
- [Modulus of the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md): $|e^{-itp^2}|=1$ and $|e^{-wx^2/2}|=e^{-(\operatorname{Re}w)x^2/2}$.
- [Mean zero and variance $1/(2h)$ of the normalized density proportional to $e^{-hx^2}$](variance-of-the-normalized-gaussian-density.md): with $h=\operatorname{Re}w_t$ for the spatial density and $h=a/c$ for the frequency density.
- The arithmetic of $1/w_t=1/(a+ib)+2it$, the identity $w_t^{1/2}w_t^{-1/2}=1$ for principal powers, the modulus of a principal power, and the minimum of a quadratic polynomial with positive leading coefficient (plain text).

## Related topics

- [Heisenberg's uncertainty principle about the mean position](heisenberg-uncertainty-centered.md): the general lower bound for the uncertainty product.
- [Fourier inversion formula](../fourier-inv-fourier-eq.md): stated with the frequency convention $e^{-2\pi i\langle v,w\rangle}$, of which the unitary angular-frequency transform used here is a rescaling.
- [Minimum uncertainty and free spreading of a Gaussian packet](../../../../Physics/quantum-theory-and-statistics/uncertainty-and-exchange/minimum-uncertainty-and-free-gaussian-spreading.md): treats the initially unchirped packet, with the time origin at minimum width.

## Expansion

- Check the free evolution as a Fourier multiplier against Teschl, §7.4, (7.38), printed p. 199, and the position variance, focusing time, minimum uncertainty product and direction of narrowing against Ozawa, §2.1, (9), (12), (15)–(18), in the variables given below.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=200), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §7.4, (7.38), printed p. 199, for the free evolution as the Fourier multiplier $e^{-itp^2}$.

- M. Ozawa, *Realization of measurement and the standard quantum limit*, in *Squeezed and Nonclassical Light* (1989), §2.1, (9), (12), (15)–(18); arXiv:1505.01083v1, pp. 2–3. In units $ℏ=1$ and mass $1/2$, with zero initial means, the real part of the initial width is $a=ω/(2|μ-ν|^2)$ and its imaginary part is $b=2ξa$ in Ozawa’s notation. The position variance, its unique focusing time and value, the minimum uncertainty product and the direction of narrowing follow in these variables.

The formulas here use this choice of units and width convention.
