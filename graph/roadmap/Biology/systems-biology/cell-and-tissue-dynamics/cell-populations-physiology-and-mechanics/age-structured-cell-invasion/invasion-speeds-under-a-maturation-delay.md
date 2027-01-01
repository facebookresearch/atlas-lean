# Invasion speeds under a maturation delay

This page concerns an age-structured model of motile cells. Their division rate is of gamma type, so newborn cells cannot divide at once, and their death rate depends on density. It asks for the dispersion relation of its travelling fronts under this maturation delay.

**Setting.** Let $u(a,x,t)$ be the density of motile cells of age $a$ (time since last division) at $x\in\mathbb R$, with total density $P=\int_0^\infty u\,da$. Cells age at unit rate, diffuse with coefficient $\kappa>0$, die at rate $\mu(a,P)\ge0$ and divide at rate $\beta(a,P)\ge0$, each division producing two newborn cells:

$$\partial_tu+\partial_au=\kappa\,\partial_x^2u-\big[\mu(a,P)+\beta(a,P)\big]u,\qquad u(0,x,t)=2\int_0^\infty\beta(a,P)\,u(a,x,t)\,da .$$

Division rates of gamma type, $\beta(a,P)=\beta\,a\,e^{-\alpha a}(1-P)$, encode a maturation delay (newborn cells cannot divide immediately). Here $\beta,\alpha,\gamma,\mu$ are positive constants, and $\alpha$ is the rate at which division potential declines with age.

Travelling fronts $u=\phi(a,z)$, $z=x-ct$, move at speed $c>0$. Where $P\to0$, they decay like $A(a)e^{-\lambda z}$ with $\lambda>0$. They satisfy the dispersion relation

$$1=2\int_0^\infty\beta(a,0)\exp\Big[-\int_0^a\big(c\lambda-\kappa\lambda^2+\mu(s,0)+\beta(s,0)\big)\,ds\Big]da$$

(see [Dispersion relation for age-structured fronts](dispersion-relation-for-age-structured-fronts.md)).

**Theorem.** For the maturation delay $\mu(a,P)=(\mu-\gamma ae^{-\alpha a})P$, $\beta(a,P)=\beta ae^{-\alpha a}(1-P)$ with $\mu>\gamma/(\alpha e)$, the dispersion relation is $1=2\beta\int_0^\infty ae^{-\alpha a}\exp\Big[-(c\lambda-\kappa\lambda^2)a-\frac{\beta}{\alpha^2}\big(1-e^{-\alpha a}(1+\alpha a)\big)\Big]da$, since $\mu(a,0)=0$.

## Depends on

- [Dispersion relation for age-structured fronts](dispersion-relation-for-age-structured-fronts.md)

## Proof depends on

- [Dispersion relation for age-structured fronts](dispersion-relation-for-age-structured-fronts.md)

## Sources

- Stéphanie M. C. Abo, Ruth E. Baker, "Survival and invasion dynamics in cell populations: an analytical framework for threshold behaviour in nonlinear age-structured models", arXiv:2511.17279 (2025; numbering as in v2; an unrefereed preprint, no published version found), model (2.2)–(2.3), Section 5.2, Case 5, Eqs. (5.16)–(5.19), <https://doi.org/10.48550/arXiv.2511.17279>.
