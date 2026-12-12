# Randles–Ševčík Reversible Cyclic-Voltammetry Peak Current

For a Nernstian redox couple under semi-infinite linear diffusion and a linear potential sweep, the current is a universal function of potential scaled by the square root of the scan rate, so the peak current is proportional to the square root of the scan rate and the peak potential is independent of it.

Consider the reduction $\mathrm{O}+ne^-\rightleftharpoons\mathrm{R}$ ($n\ge1$) at a planar electrode of area $A>0$, with only O present initially at concentration $c^*>0$, equal diffusion coefficients $D_O=D_R=D>0$, formal potential $E^{0\prime}$ (so $E_{1/2}=E^{0\prime}$), temperature $T$, and potential $E(t)=E_i-vt$ with sweep rate $v>0$. Set $a=nFv/(RT)$ and $\theta=\exp[nF(E_i-E^{0\prime})/(RT)]>0$. Semi-infinite diffusion, Nernstian surface equilibrium $c_O(0,t)/c_R(0,t)=\exp[nF(E(t)-E^{0\prime})/(RT)]$ and flux balance reduce the problem to finding $i(t)=nFAc^*\sqrt{\pi Da}\,\chi(at)$, where $\chi$ solves the Abel integral equation

$$
\int_0^{s}\frac{\chi(z)}{\sqrt{s-z}}\,dz=\frac{1}{1+\theta e^{-s}},\qquad s>0.
$$

This equation has a unique solution $\chi\in L^1_{loc}([0,\infty))$; it is continuous on $(0,\infty)$ with $\chi(s)\sim\pi^{-1}(1+\theta)^{-1}s^{-1/2}$ as $s\to0^+$, a start-up transient that vanishes as $\theta\to\infty$. As $\theta\to\infty$ (initial potential far positive of $E^{0\prime}$), $\chi(s)-X(s-\ln\theta)\to0$ uniformly on $[\delta,\infty)$ for every $\delta>0$, for a universal profile $X$ that depends only on $nF(E-E_{1/2})/(RT)=\ln\theta-s$, and $\sqrt{\pi}\,X$ attains its maximum value $\approx0.4463$ at a single point, corresponding to $nF(E_p-E_{1/2})/(RT)\approx-1.109$. Consequently, in this limit,

$$
i_p\approx0.4463\,nFAc^*\left(\frac{nFvD}{RT}\right)^{1/2},\qquad E_p\approx E_{1/2}-1.109\,\frac{RT}{nF},
$$

so $i_p\propto v^{1/2}$ and $E_p$ is independent of $v$; the constants are values of the universal profile to the stated precision.

## Context

The Randles–Ševčík equation is the basic quantitative law of cyclic and linear-sweep voltammetry, used to extract diffusion coefficients and to diagnose diffusion-controlled reversible electron transfer through the square-root scaling of the peak current with scan rate.

## Depends on

None.

## Proof depends on

None.

## Expansion

Laplace transformation of Fick's second law with the flux condition $i/(nFA)=D\,\partial_xc_O(0,t)$ gives $c_O(0,t)=c^*-(nFA\sqrt{\pi D})^{-1}\int_0^ti(\tau)(t-\tau)^{-1/2}d\tau$, and $c_O+c_R=c^*$ at the surface when $D_O=D_R$; combining with the Nernst condition and substituting the scaled current yields the Abel equation. Since the right-hand side $g$ is smooth, the Abel inversion $\chi(s)=\pi^{-1}\big(g(0)s^{-1/2}+\int_0^sg'(z)(s-z)^{-1/2}dz\big)$ gives the unique locally integrable solution, with $g(0)=1/(1+\theta)\to0$ as $\theta\to\infty$. The limit $\theta\to\infty$ replaces $g$ by the logistic function of $s-\ln\theta$ on the whole line, and translation invariance gives the universal profile and the $v^{1/2}$ scaling. Remaining sub-lemmas: uniqueness of the maximizer of $X$ (unimodality of the half-derivative of the logistic function), uniform convergence of the finite-$\theta$ solution to the translate, and certified numerical evaluation of the maximum value and location.

## Sources

- [J. E. B. Randles, A cathode ray polarograph. Part II.—The current-voltage curves, Trans. Faraday Soc. 44 (1948) 327–338](https://doi.org/10.1039/TF9484400327)
- [A. Ševčík, Oscillographic polarography with periodical triangular voltage, Collect. Czech. Chem. Commun. 13 (1948) 349–377](https://doi.org/10.1135/cccc19480349)
