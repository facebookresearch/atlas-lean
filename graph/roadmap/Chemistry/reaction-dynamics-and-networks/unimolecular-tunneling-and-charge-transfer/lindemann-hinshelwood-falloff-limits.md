# Lindemann–Hinshelwood Unimolecular Falloff Theorem

Under the steady-state approximation for the activated molecule, the Lindemann mechanism gives an effective first-order rate $k_{\mathrm{uni}}=k_1k_2[\mathrm{M}]/(k_{-1}[\mathrm{M}]+k_2)$ that rises strictly with bath-gas concentration from a second-order low-pressure regime to a finite high-pressure limit.

Consider the mechanism $\mathrm{A}+\mathrm{M}\rightleftharpoons\mathrm{A}^*+\mathrm{M}$ with activation and deactivation rate constants $k_1>0$ and $k_{-1}>0$, followed by $\mathrm{A}^*\to\mathrm{P}$ with rate constant $k_2>0$. Let $x=[\mathrm{M}]\ge 0$ be the constant bath-gas concentration. Setting $d[\mathrm{A}^*]/dt=0$ gives $[\mathrm{A}^*]=k_1x[\mathrm{A}]/(k_{-1}x+k_2)$, so $d[\mathrm{P}]/dt=k_{\mathrm{uni}}(x)[\mathrm{A}]$ with

$$
k_{\mathrm{uni}}(x)=\frac{k_1k_2\,x}{k_{-1}x+k_2},\qquad x\ge 0 .
$$

**Statement.** Define $k_\infty=k_1k_2/k_{-1}$. Then:

1. $k_{\mathrm{uni}}$ is strictly increasing on $[0,\infty)$, with $k_{\mathrm{uni}}'(x)=k_1k_2^2/(k_{-1}x+k_2)^2>0$, and $0\le k_{\mathrm{uni}}(x)<k_\infty$ for all $x\ge 0$.
2. High-pressure limit: $k_{\mathrm{uni}}(x)\to k_\infty$ as $x\to\infty$.
3. Low-pressure limit: $k_{\mathrm{uni}}(x)/x\to k_1$ as $x\to 0^+$, so the rate becomes second order, $k_{\mathrm{uni}}(x)[\mathrm{A}]\sim k_1[\mathrm{M}][\mathrm{A}]$.
4. Half-falloff: $k_{\mathrm{uni}}(x)=k_\infty/2$ if and only if $x=x_{1/2}=k_2/k_{-1}$.
5. Reciprocal linearity: for $x>0$, $1/k_{\mathrm{uni}}(x)=1/k_\infty+1/(k_1x)$.

## Context

The Lindemann–Hinshelwood mechanism explains why gas-phase unimolecular reactions are first order at high pressure and second order at low pressure. The reduced pressure $k_1[\mathrm{M}]/k_\infty$ and the factor $x/(1+x)$ it produces are the starting point of all falloff representations.

## Depends on

None.

## Proof depends on

None.

## Expansion

All five items follow from elementary algebra and calculus on the rational function $k_{\mathrm{uni}}$: differentiate by the quotient rule, compare $k_\infty-k_{\mathrm{uni}}(x)=k_1k_2^2/(k_{-1}(k_{-1}x+k_2))>0$, take limits of a rational function, solve the linear equation $2k_{-1}x\,k_2=k_{-1}x\,k_2+k_2^2$ for the half-falloff point, and invert. A full treatment also justifies the steady-state step as the leading term of a singular-perturbation (Tikhonov) reduction of the linear rate equations when $k_{-1}x+k_2$ is large compared with $k_1x$. Prerequisites are the statement of the linear kinetic system and the Tikhonov reduction theorem for linear fast–slow systems.

## Sources

- [F. A. Lindemann, Discussion on the radiation theory of chemical action, Trans. Faraday Soc. 17 (1922) 598–606](https://doi.org/10.1039/tf9221700598)
