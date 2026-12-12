# Harada-Sasa Equality

In a Langevin nonequilibrium steady state, the mean heat dissipation rate equals the friction coefficient times the squared mean velocity plus the frequency integral of the violation of the fluctuation-response relation.

Let $x(t)$ take values on the circle $\mathbb{R}/\ell\mathbb{Z}$, $\ell>0$, and obey the overdamped Langevin equation

$$
\gamma\,\dot x(t)=F(x(t))+\varepsilon f^{p}(t)+\xi(t),\qquad \langle\xi(t)\xi(s)\rangle=2\gamma T\,\delta(t-s),
$$

with friction $\gamma>0$, temperature $T>0$ (with $k_{B}=1$), a smooth $\ell$-periodic force $F$ (not necessarily a gradient), Gaussian white noise $\xi$, and a small bounded probe force $\varepsilon f^{p}$. At $\varepsilon=0$ there is a unique steady state; write $\langle\cdot\rangle$ for steady-state averages, $\bar v=\langle\dot x\rangle$, and $J=(\gamma\dot x-\xi)\circ\dot x=F(x)\circ\dot x$ for the heat dissipation rate (Stratonovich product). Let $C(t)=\langle(\dot x(t)-\bar v)(\dot x(0)-\bar v)\rangle$ and $R(t)=\delta\langle\dot x(t)\rangle/\delta(\varepsilon f^{p}(0))$ at $\varepsilon=0$, both as tempered distributions in $t$, with Fourier transforms $\tilde C(\omega)=\int C(t)e^{i\omega t}dt$ and $\tilde R(\omega)=\int R(t)e^{i\omega t}dt$, and let $\tilde R'=\operatorname{Re}\tilde R$. Then $\tilde C(\omega)-2T\tilde R'(\omega)$ is integrable on $\mathbb{R}$ and

$$
\langle J\rangle=\gamma\left\{\bar v^{2}+\int_{-\infty}^{\infty}\big[\tilde C(\omega)-2T\tilde R'(\omega)\big]\frac{d\omega}{2\pi}\right\}.
$$

The singular parts $(2T/\gamma)\delta(t)$ of $C$ and $\gamma^{-1}\delta(t)$ of $R$ cancel in the integrand.

## Context

The equality turns the familiar equilibrium fluctuation-dissipation theorem into a quantitative measure of energy dissipation away from equilibrium and is used to estimate dissipation in molecular motors and active colloids from measured fluctuations and responses.

## Depends on

None.

## Proof depends on

None.

## Expansion

Using the steady-state Fokker-Planck equation, one derives the response formula $R(t)=\frac{1}{2\gamma T}\langle\dot x(t)\,(\gamma\dot x(0)-F(x(0)))\rangle$ for $t>0$ (Girsanov or Novikov-Furutsu argument), with $R(t)=0$ for $t<0$. Then $C(t)-2TR(t)$ for $t>0$ reduces to a correlation involving $F(x(0))$, and symmetrizing in $t$ gives the time-domain identity whose $t\to0$ limit, by Parseval, is the frequency integral. Evaluating the equal-time limit requires the Ito-Stratonovich correction converting $\langle F(x)\circ\dot x\rangle$ into $\gamma^{-1}\langle F^{2}\rangle+(T/\gamma)\langle F'\rangle$. Key sub-lemmas: existence, uniqueness and smoothness of the stationary density on the circle, exponential decay of correlations, the Girsanov response formula, and distributional Fourier analysis of the singular parts.

## Sources

- [T. Harada and S. Sasa, Equality connecting energy dissipation with a violation of the fluctuation-response relation, Phys. Rev. Lett. 95 (2005) 130602](https://doi.org/10.1103/PhysRevLett.95.130602)
