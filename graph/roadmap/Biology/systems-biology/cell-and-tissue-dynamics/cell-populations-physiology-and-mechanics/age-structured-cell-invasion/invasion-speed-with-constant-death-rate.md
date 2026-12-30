# Invasion speed with constant death rate

This page concerns an age-structured model of motile, dividing cells. Their death rate is constant, and their division rate falls linearly with density, independently of age. It asks what the dispersion relation of its travelling fronts reduces to.

**Setting.** Let $u(a,x,t)$ be the density of motile cells of age $a$ (time since last division) at $x\in\mathbb R$, with total density $P=\int_0^\infty u\,da$. Cells age at unit rate, diffuse with coefficient $\kappa>0$, die at rate $\mu(a,P)\ge0$ and divide at rate $\beta(a,P)\ge0$, each division producing two newborn cells:

$$\partial_tu+\partial_au=\kappa\,\partial_x^2u-\big[\mu(a,P)+\beta(a,P)\big]u,\qquad u(0,x,t)=2\int_0^\infty\beta(a,P)\,u(a,x,t)\,da .$$

Here $\mu$ and $\beta$ on the right-hand sides of the rates are positive constants, and the factor $1-P$ models contact inhibition. Travelling fronts $u=\phi(a,x-ct)$ move at speed $c>0$. Where $P\to0$, they decay like $A(a)e^{-\lambda(x-ct)}$ with $\lambda>0$. They satisfy the dispersion relation

$$1=2\int_0^\infty\beta(a,0)\exp\Big[-\int_0^a\big(c\lambda-\kappa\lambda^2+\mu(s,0)+\beta(s,0)\big)\,ds\Big]da$$

(see [Dispersion relation for age-structured fronts](dispersion-relation-for-age-structured-fronts.md)). For age-independent rates, the source's moment system closes in the total density: $P$ obeys $\partial_tP=\kappa\,\partial_x^2P+[\beta(P)-\mu(P)]P$.

**Theorem.** For $\mu(a,P)=\mu$ and $\beta(a,P)=\beta(1-P)$ the dispersion relation reduces to $\kappa\lambda^2-c\lambda+(\beta-\mu)=0$.

## Depends on

- [Dispersion relation for age-structured fronts](dispersion-relation-for-age-structured-fronts.md)
- [Fisher–KPP closure for age-independent rates](fisher-kpp-closure-for-age-independent-rates.md)

## Proof depends on

- [Dispersion relation for age-structured fronts](dispersion-relation-for-age-structured-fronts.md)
- [Fisher–KPP closure for age-independent rates](fisher-kpp-closure-for-age-independent-rates.md)

## Sources

- Stéphanie M. C. Abo, Ruth E. Baker, "Survival and invasion dynamics in cell populations: an analytical framework for threshold behaviour in nonlinear age-structured models", arXiv:2511.17279 (2025; numbering as in v2; an unrefereed preprint, no published version found), model (2.2)–(2.3), Section 5.2, Case 1, Eqs. (5.11)–(5.13), <https://doi.org/10.48550/arXiv.2511.17279>.
