# Stationary temperature density under the zero-current ENSO closure

Bianucci and coauthors consider a recharge oscillator in which the white noise forcing has a factor $1+\beta T$, with $T$ the sea surface temperature anomaly near the equator in the eastern Pacific. They use the [Stratonovich convention](../../../Probability/stochastic-calculus/stochastic-differential-equations/ito-stratonovich-capstone/stratonovich-integral-for-continuous-semimartingales.md). They measure thermocline displacement by averaging its eastern and western values. Let $h$ be this average after centring. To close the stationary Fokker–Planck equation they assume that the first moment of $h$ at each fixed $T$ vanishes: for joint density $\sigma_s$ they set $\int_{\mathbb R}h\,\sigma_s(h,T)\,dh=0$. This is a modelling assumption, not a conclusion about the joint law.

Let $D>0$ be the diffusion coefficient, $\lambda>0$ the damping rate and $\beta>0$ the relative strength of the multiplicative forcing. Assume

$$
\mu=1+\frac{\lambda}{D\beta^2}>3.
$$

For the temperature marginal $p:\mathbb R\to[0,\infty)$, the reduced problem prescribes $p(T)=0$ for $T\le -1/\beta$, unit integral over $\mathbb R$ and the classical zero-current equation on $T>-1/\beta$:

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

- [Marginal density in the second coordinate](../../../Probability/distributions/distribution-functions/probability-density-functions/marginal-snd.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. The authors describe a power law on the warm side of this profile (§6.3, p. 16). They distinguish the profile obtained with their closure from an exact stationary density for the full two-variable equation (§6.3, p. 15; Appendix C, p. 26).

## Sources

- M. Bianucci, A. Capotondi, R. Mannella and S. Merlino, [*Linear or Nonlinear Modeling for ENSO Dynamics?*](https://www.mdpi.com/2073-4433/9/11/435/pdf?version=1541680400), *Atmosphere* 9 (8 November 2018), 435, §§2–5, pp. 4–10, Eqs. (13)–(15) and (17); §6.3, pp. 15–16, Eqs. (29)–(31); Appendix C, pp. 26–27, Eqs. (A16)–(A18) and the restriction on $\mu$ following (A18).
