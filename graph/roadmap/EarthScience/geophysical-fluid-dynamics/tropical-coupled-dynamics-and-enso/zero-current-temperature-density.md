# Stationary temperature density under the zero-current ENSO closure

At time $t\ge 0$, let $T$ measure anomalous sea surface temperature in the equatorial part of the eastern Pacific. Write $h_W,h_E$ for the western and eastern thermocline depth anomalies and $h_0=(h_W+h_E)/2$ for their spatial mean. All these variables are real. The subscript in $h_0$ distinguishes an unshifted variable, not an initial value.

Take real constants $\omega,\lambda,D,\beta>0$ for the coupling frequency, damping rate, diffusion coefficient and relative strength of the multiplicative forcing. In the white-noise approximation of Bianucci and coauthors, a single standard real Brownian motion $W$ drives the temperature. In Stratonovich notation the model is

$$
\begin{aligned}
dh_0&=-\omega T\,dt,\\
dT&=(\omega h_0-\lambda T)\,dt+\sqrt{2D}(1+\beta T)\circ dW.
\end{aligned}
$$

With $h=h_0+D\beta/\omega$, the Itô drift of $T$ is $\omega h-(\lambda-D\beta^2)T$. For a stationary joint density $\sigma_s(h,T)$ the authors close the marginal equation by assuming

$$
\int_{\mathbb R}h\,\sigma_s(h,T)\,dh=0
$$

at each fixed $T$. This is a modelling assumption, not a conclusion about the joint law.

Assume $\mu=1+\lambda/(D\beta^2)>3$. For the temperature marginal $p:\mathbb R\to[0,\infty)$, the reduced problem prescribes $p(T)=0$ for $T\le -1/\beta$, unit integral over $\mathbb R$ and the classical zero-current equation on $T>-1/\beta$:

$$
(1+\beta T)^2p'(T)+\beta(2+\mu\beta T)p(T)=0.
$$

A normalized solution of this reduced problem is

$$
p(T)=\begin{cases}
\displaystyle\frac{\beta\,x(T)^\mu e^{-x(T)}}{(\mu-2)\Gamma(\mu-1)}, & T>-1/\beta,\\[6pt]
0, & T\le -1/\beta,
\end{cases}
\qquad x(T)=\frac{\mu-2}{1+\beta T}\quad(T>-1/\beta),
$$

where $\Gamma$ is Euler's gamma function.

## Depends on

- [Real Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Fisk–Stratonovich integral](../../../Probability/stochastic-calculus/stochastic-differential-equations/ito-stratonovich-capstone/stratonovich-integral-for-continuous-semimartingales.md)
- [Marginal density in the second coordinate](../../../Probability/distributions/distribution-functions/probability-density-functions/marginal-snd.md)
- [Gamma function](../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md): only the definition for positive real arguments.

## Proof depends on

- [Itô processes and their quadratic variation](../../../Probability/stochastic-calculus/it-s-formula/ito-processes-and-their-quadratic-variation.md)
- [Change of variables on the real line](../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md)
- [Euler's gamma integral](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-moments/lintegral-rpow-mul-exp-neg-mul-ioi.md)

## Remarks

The source's claims beyond the statement above. The authors describe a power law on the warm side of this profile (§6.3, p. 16). They distinguish the profile obtained with their closure from an exact stationary density for the full two-variable equation (§6.3, p. 15; Appendix C, p. 26).

## Sources

- M. Bianucci, A. Capotondi, R. Mannella and S. Merlino, [*Linear or Nonlinear Modeling for ENSO Dynamics?*](https://mdpi-res.com/d_attachment/atmosphere/atmosphere-09-00435/article_deploy/atmosphere-09-00435.pdf?version=1541680400), *Atmosphere* 9 (8 November 2018), 435, §§2–5, pp. 4–10, Eqs. (13)–(15), the white-noise covariance preceding (17) and Eq. (17); §6.4, p. 19, Eqs. (33)–(34) and the shift between them; §6.3, pp. 15–16, Eqs. (29)–(31); Appendix C, pp. 26–27, Eqs. (A16)–(A18) and the restriction on $\mu$ following (A18).
