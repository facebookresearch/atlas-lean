# Invasion speed with density-dependent death rate

This page concerns an age-structured model of motile, dividing cells. Their death rate grows linearly with density, and their division rate falls linearly with density, both independently of age. It asks for the minimal speed at which the population invades.

**Setting.** Let $u(a,x,t)$ be the density of motile cells of age $a$ (time since last division) at $x\in\mathbb R$, with total density $P=\int_0^\infty u\,da$. Cells age at unit rate, diffuse with coefficient $\kappa>0$, die at rate $\mu(a,P)\ge0$ and divide at rate $\beta(a,P)\ge0$, each division producing two newborn cells:

$$\partial_tu+\partial_au=\kappa\,\partial_x^2u-\big[\mu(a,P)+\beta(a,P)\big]u,\qquad u(0,x,t)=2\int_0^\infty\beta(a,P)\,u(a,x,t)\,da .$$

Travelling fronts $u=\phi(a,x-ct)$ move at speed $c>0$. Where $P\to0$, they decay like $A(a)e^{-\lambda(x-ct)}$ with $\lambda>0$. They satisfy the dispersion relation

$$1=2\int_0^\infty\beta(a,0)\exp\Big[-\int_0^a\big(c\lambda-\kappa\lambda^2+\mu(s,0)+\beta(s,0)\big)\,ds\Big]da$$

(see [Dispersion relation for age-structured fronts](dispersion-relation-for-age-structured-fronts.md)). For age-independent rates, the source's moment system closes in the total density: $P$ obeys $\partial_tP=\kappa\,\partial_x^2P+[\beta(P)-\mu(P)]P$. The speed $c_{\mathrm{lin}}$ is the wave speed obtained by writing this equation for a front $P=U(x-ct)$ and linearizing it about extinction, $U=0$.

## Depends on

- [Dispersion relation for age-structured fronts](dispersion-relation-for-age-structured-fronts.md)
- [Fisher–KPP closure for age-independent rates](fisher-kpp-closure-for-age-independent-rates.md)

## Proof depends on

- [Dispersion relation for age-structured fronts](dispersion-relation-for-age-structured-fronts.md)
- [Fisher–KPP closure for age-independent rates](fisher-kpp-closure-for-age-independent-rates.md)

## Expansion

A source check should state, for $\mu(a,P)=\mu P$ and $\beta(a,P)=\beta(1-P)$ with positive constants $\mu$ and $\beta$, the conditions under which a least wave speed exists and is the speed of invasion, and that speed.

## Sources

- Stéphanie M. C. Abo, Ruth E. Baker, "Survival and invasion dynamics in cell populations: an analytical framework for threshold behaviour in nonlinear age-structured models", arXiv:2511.17279 (2025; numbering as in v2; an unrefereed preprint, no published version found), model (2.2)–(2.3), Section 5.1 (moment-system speed $c_{\mathrm{lin}}$), Section 5.2, Case 1b, Eqs. (5.14)–(5.15), <https://doi.org/10.48550/arXiv.2511.17279>.
