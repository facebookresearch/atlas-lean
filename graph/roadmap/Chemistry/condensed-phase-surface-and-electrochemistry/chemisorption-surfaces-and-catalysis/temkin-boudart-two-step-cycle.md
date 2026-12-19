# Temkin–Boudart Two-Step Catalytic Cycle Rate Theorem

For a catalytic cycle of two elementary steps on $L$ sites, the steady-state turnover rate is exactly $r=L(k_1k_2-k_{-1}k_{-2})/(k_1+k_{-1}+k_2+k_{-2})$; it factorizes as a forward rate times $1-e^{-\mathcal{A}/RT}$ with $\mathcal{A}$ the overall affinity, and never exceeds either forward rate.

Consider the cycle

$$
{*}+\mathrm{A}\rightleftharpoons{*}\mathrm{I}+\mathrm{B}\quad(k_1,k_{-1}),\qquad {*}\mathrm{I}+\mathrm{C}\rightleftharpoons{*}+\mathrm{D}\quad(k_2,k_{-2}),
$$

on $L>0$ sites, with overall reaction $\mathrm{A}+\mathrm{C}\rightleftharpoons\mathrm{B}+\mathrm{D}$. The four pseudo-first-order constants $k_{\pm1},k_{\pm2}>0$ include the fixed gas pressures, and the free-site and intermediate fractions $\theta_*,\theta_I\ge0$ satisfy $\theta_*+\theta_I=1$ and

$$
\frac{d\theta_I}{dt}=k_1\theta_*-k_{-1}\theta_I-k_2\theta_I+k_{-2}\theta_*.
$$

Let $\Sigma=k_1+k_{-1}+k_2+k_{-2}$. Then:

**(i)** The steady state is unique, $\theta_*=(k_{-1}+k_2)/\Sigma$ and $\theta_I=(k_1+k_{-2})/\Sigma$, and it is globally attracting.

**(ii)** The turnover rate $r=L(k_1\theta_*-k_{-1}\theta_I)=L(k_2\theta_I-k_{-2}\theta_*)$ equals

$$
r=\frac{L(k_1k_2-k_{-1}k_{-2})}{\Sigma}.
$$

**(iii)** If the constants obey detailed balance, $k_1k_2/(k_{-1}k_{-2})=\exp(\mathcal{A}/RT)$, where $\mathcal{A}$ is the De Donder affinity of the overall reaction at the given pressures, then $r=\frac{Lk_1k_2}{\Sigma}\big(1-e^{-\mathcal{A}/RT}\big)$; in particular $r$ has the sign of $\mathcal{A}$ and vanishes exactly at equilibrium.

**(iv)** $r\le Lk_1k_2/(k_1+k_2)\le L\min(k_1,k_2)$, and as $k_2+k_{-2}\to0$ with $k_1,k_{-1}$ fixed, $r=L(k_1k_2-k_{-1}k_{-2})/(k_1+k_{-1})+o(k_2+k_{-2})$: only in such limits does one step become rate determining.

## Context

Boudart's two-step model, building on Temkin's steady-state theory of catalytic cycles, is the minimal exactly solvable catalytic cycle. It shows how turnover is controlled jointly by both steps and how the overall thermodynamic driving force enters through a single factor.

## Depends on

None.

## Proof depends on

None.

## Expansion

With $\theta_*=1-\theta_I$, the coverage equation is $d\theta_I/dt=(k_1+k_{-2})-\Sigma\theta_I$, a linear ODE with unique, globally attracting fixed point $\theta_I=(k_1+k_{-2})/\Sigma$. Substituting into $k_1\theta_*-k_{-1}\theta_I$ gives $(k_1k_{-1}+k_1k_2-k_{-1}k_1-k_{-1}k_{-2})/\Sigma$, and the two expressions for $r$ agree at steady state. Factoring $k_1k_2$ and using detailed balance gives (iii), while (iv) uses $\Sigma\ge k_1+k_2$, $k_1k_2/(k_1+k_2)\le\min(k_1,k_2)$, and a first-order expansion in $k_2,k_{-2}$ (the remainder is $O\big((k_2+k_{-2})^2\big)$ after the leading linear term). The prerequisites are linear ODEs, rational-function algebra, and the thermodynamic consistency relation between rate constants and the overall equilibrium constant.

## Sources

- [M. Boudart, Two-step catalytic reactions, AIChE J. 18 (1972) 465–478](https://doi.org/10.1002/aic.690180303)
