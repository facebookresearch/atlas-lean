# Invasion speeds under a maturation delay

This page concerns an age-structured model of motile cells. Their division rate is of gamma type, so newborn cells cannot divide at once, and their death rate depends on density. It asks how the speed from a moment closure compares with the exact minimal speed of invasion.

**Setting.** Let $u(a,x,t)$ be the density of motile cells of age $a$ (time since last division) at $x\in\mathbb R$, with total density $P=\int_0^\infty u\,da$. Cells age at unit rate, diffuse with coefficient $\kappa>0$, die at rate $\mu(a,P)\ge0$ and divide at rate $\beta(a,P)\ge0$, each division producing two newborn cells:

$$\partial_tu+\partial_au=\kappa\,\partial_x^2u-\big[\mu(a,P)+\beta(a,P)\big]u,\qquad u(0,x,t)=2\int_0^\infty\beta(a,P)\,u(a,x,t)\,da .$$

Division rates of gamma type, $\beta(a,P)=\beta\,a\,e^{-\alpha a}(1-P)$, encode a maturation delay (newborn cells cannot divide immediately). Here $\beta,\alpha,\gamma,\mu$ are positive constants, and $\alpha$ is the rate at which division potential declines with age.

Travelling fronts $u=\phi(a,z)$, $z=x-ct$, move at speed $c>0$. Where $P\to0$, they decay like $A(a)e^{-\lambda z}$ with $\lambda>0$. They satisfy the dispersion relation

$$1=2\int_0^\infty\beta(a,0)\exp\Big[-\int_0^a\big(c\lambda-\kappa\lambda^2+\mu(s,0)+\beta(s,0)\big)\,ds\Big]da ,$$

and the minimal wave speed $c_{\min}$ is the least $c>0$ for which some $\lambda>0$ solves it ([Dispersion relation for age-structured fronts](dispersion-relation-for-age-structured-fronts.md)).

The moment system uses the age moments $U(z)=\int_0^\infty\phi\,da$, $V(z)=\int_0^\infty e^{-\alpha a}\phi\,da$, $W(z)=\int_0^\infty ae^{-\alpha a}\phi\,da$ and $\tilde I_k(z)=\int_0^\infty a^ke^{-2\alpha a}\phi\,da$ for $k=0,1,2$. For the rates below, these moments obey

$$\begin{aligned}-cU'&=\kappa U''-\mu U^2+\gamma UW+\beta(1-U)W,\\-cV'&=\kappa V''-(\mu U+\alpha)V+\gamma U\tilde I_1+\beta(1-U)(2W-\tilde I_1),\\-cW'&=\kappa W''-(\mu U+\alpha)W+V+\gamma U\tilde I_2-\beta(1-U)\tilde I_2.\end{aligned}$$

The speed $c_{\mathrm{lin}}$ is the wave speed obtained by linearizing this system about the extinction state $U=V=W=\tilde I_k=0$. This assumes that all age classes vanish uniformly at the front.

**Theorem.** For the maturation delay $\mu(a,P)=(\mu-\gamma ae^{-\alpha a})P$, $\beta(a,P)=\beta ae^{-\alpha a}(1-P)$ with $\mu>\gamma/(\alpha e)$, linearizing the moment system gives $c_{\mathrm{lin}}=2\sqrt{\kappa(\sqrt{2\beta}-\alpha)}$, invasion requires $2\beta>\alpha^2$, and $c_{\min}$ is the least $c$ for which some $\lambda>0$ solves $1=2\beta\int_0^\infty ae^{-\alpha a}\exp\Big[-(c\lambda-\kappa\lambda^2)a-\frac{\beta}{\alpha^2}\big(1-e^{-\alpha a}(1+\alpha a)\big)\Big]da$, the dispersion relation with $\mu(a,0)=0$; the source finds numerically that $c_{\min}<c_{\mathrm{lin}}$ there, so the moment-closure speed overestimates the invasion speed.

## Expansion

For the maturation-delay rates the dispersion relation is solved numerically. Young cells dominate the leading edge and have little division potential under a maturation delay. This is why the exact speed falls below the moment-closure speed, which assumes that all ages decay uniformly.

## Sources

- Stéphanie M. C. Abo, Ruth E. Baker, "Survival and invasion dynamics in cell populations: an analytical framework for threshold behaviour in nonlinear age-structured models", arXiv:2511.17279 (2025), Section 5.2, Case 5, Eqs. (5.16)–(5.19), <https://doi.org/10.48550/arXiv.2511.17279>.
