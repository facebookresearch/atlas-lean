# MCA drift under team-game adaptive dynamics

How the mean competitive ability (MCA) of a function-valued team-game strategy changes over time under the constrained adaptive dynamics, both on the constraint boundary MCA = 1/2 and strictly below it.

**Setting.** In the function-valued team game, a strategy is $f:[0,1]\to[0,\infty)$ with $\int_0^1f>0$ and mean competitive ability $\mathrm{MCA}(f)=\int_0^1xf/\int_0^1f\le\tfrac12$. The payoff is $E[f,g]=\int_0^1f(x)\big(\int_0^xg-\int_x^1g\big)dx$, and the same formulas define $\mathrm{MCA}$ and $E$ for other bounded measurable functions. The selection gradient is $\nabla E(f)(x)=\int_0^xf-\int_x^1f$. The constrained selection gradient is $Af=\nabla E(f)$ when $\mathrm{MCA}(f)<\tfrac12$. Whenever $\mathrm{MCA}(f)\ge\tfrac12$, it is $Af=\nabla E(f)-12\langle x-\tfrac12,\nabla E(f)\rangle\,(x-\tfrac12)$, the selection gradient with its component along $x-\tfrac12$ removed. Here $\langle\cdot,\cdot\rangle$ is the inner product of $L^2[0,1]$ and $12=1/\|x-\tfrac12\|^2$. Let $\alpha_t$ solve the constrained adaptive dynamics $\dot\alpha=A\alpha$, $\alpha_0=f_0$.

**Lemma.** If $\int_0^1\alpha_t\ne0$ and $\mathrm{MCA}(\alpha_t)=\tfrac12$, then $\frac{d}{dt}\mathrm{MCA}(\alpha_t)=0$. If $0<\mathrm{MCA}(\alpha_t)<\tfrac12$ and $\alpha_t>0$, then $\mathrm{MCA}(\alpha_t)$ is increasing, with

$$\frac{d}{dt}\mathrm{MCA}(\alpha_t)>2\Big(\tfrac12-\mathrm{MCA}(\alpha_t)\Big)^2 .$$

## Depends on

- [Constrained adaptive dynamics of the function-valued team game](constrained-adaptive-dynamics-of-the-function-valued-team-game.md)

## Proof depends on

None.

## Expansion

The MCA bound follows from $\int_0^1\nabla E(f)=2(\tfrac12-\mathrm{MCA}(f))\int_0^1f$ and the analogous moment identity.

## Sources

- Carl-Joar Karlsson, Philip Gerlee and Julie Rowlett, "An adaptive dynamics framework for microbial ecology and evolution", Scientific Reports 15 (2025), 24307, <https://doi.org/10.1038/s41598-025-08636-5>; numbering as in arXiv:2401.17090: Lemma 3.7.
