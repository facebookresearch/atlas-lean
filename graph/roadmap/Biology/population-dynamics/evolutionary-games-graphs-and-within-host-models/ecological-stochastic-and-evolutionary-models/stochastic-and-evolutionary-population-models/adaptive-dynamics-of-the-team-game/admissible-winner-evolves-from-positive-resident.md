# Admissible winner evolves from positive resident

Whether running the constrained adaptive dynamics of the function-valued team game briefly, from a non-constant resident strategy bounded away from zero, yields an admissible strategy that defeats that resident.

**Setting.** In the function-valued team game, a strategy (an admissible strategy) is $f:[0,1]\to[0,\infty)$ with $\int_0^1f>0$ and mean competitive ability $\mathrm{MCA}(f)=\int_0^1xf/\int_0^1f\le\tfrac12$. The payoff is $E[f,g]=\int_0^1f(x)\big(\int_0^xg-\int_x^1g\big)dx$, and the same formulas define $\mathrm{MCA}$ and $E$ for other bounded measurable functions; $f$ defeats $g$ when $E[f,g]>0$. The selection gradient is $\nabla E(f)(x)=\int_0^xf-\int_x^1f$. The constrained selection gradient is $Af=\nabla E(f)$ when $\mathrm{MCA}(f)<\tfrac12$. Whenever $\mathrm{MCA}(f)\ge\tfrac12$, it is $Af=\nabla E(f)-12\langle x-\tfrac12,\nabla E(f)\rangle\,(x-\tfrac12)$, the selection gradient with its component along $x-\tfrac12$ removed. Here $\langle\cdot,\cdot\rangle$ is the inner product of $L^2[0,1]$ and $12=1/\|x-\tfrac12\|^2$. Let $\alpha_t$ solve the constrained adaptive dynamics $\dot\alpha=A\alpha$, $\alpha_0=f_0$.

**Corollary.** Let $f_0$ be a bounded measurable strategy that is not constant, with $f_0\ge K$ for some $K>0$. Then the adaptive dynamics evolves to a strategy which defeats $f_0$: for all sufficiently small $t>0$, $\alpha_t$ is a strategy and $E[\alpha_t,f_0]>0$.

## Depends on

- [Constrained adaptive dynamics of the function-valued team game](constrained-adaptive-dynamics-of-the-function-valued-team-game.md)

## Proof depends on

- [Bounded-below team strategies stay admissible](bounded-below-team-strategies-stay-admissible.md)
- [Evolved strategy defeats a non-constant resident](evolved-strategy-defeats-a-non-constant-resident.md)

## Sources

- Carl-Joar Karlsson, Philip Gerlee and Julie Rowlett, "An adaptive dynamics framework for microbial ecology and evolution", Scientific Reports 15 (2025), 24307, <https://doi.org/10.1038/s41598-025-08636-5>; numbering as in arXiv:2401.17090: Corollary 3.12.
