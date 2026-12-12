# Evolved strategy defeats a non-constant resident

Whether a strategy evolved for a short time by the constrained adaptive dynamics of the function-valued team game wins against the resident strategy it started from.

**Setting.** In the function-valued team game, a strategy is $f:[0,1]\to[0,\infty)$ with $\int_0^1f>0$ and mean competitive ability $\mathrm{MCA}(f)=\int_0^1xf/\int_0^1f\le\tfrac12$. The payoff is $E[f,g]=\int_0^1f(x)\big(\int_0^xg-\int_x^1g\big)dx$, and the same formulas define $\mathrm{MCA}$ and $E$ for other bounded measurable functions. The selection gradient is $\nabla E(f)(x)=\int_0^xf-\int_x^1f$. The constrained selection gradient is $Af=\nabla E(f)$ when $\mathrm{MCA}(f)<\tfrac12$. Whenever $\mathrm{MCA}(f)\ge\tfrac12$, it is $Af=\nabla E(f)-12\langle x-\tfrac12,\nabla E(f)\rangle\,(x-\tfrac12)$, the selection gradient with its component along $x-\tfrac12$ removed. Here $\langle\cdot,\cdot\rangle$ is the inner product of $L^2[0,1]$, $\|\cdot\|$ is its norm and $12=1/\|x-\tfrac12\|^2$. Let $\alpha_t$ solve the constrained adaptive dynamics $\dot\alpha=A\alpha$, $\alpha_0=f_0$.

**Lemma.** If $f_0$ is nonnegative, bounded, measurable and not constant, then for all sufficiently small $t>0$, $E[\alpha_t,f_0]>0$: the evolved strategy defeats the initial one.

## Depends on

- [Constrained adaptive dynamics of the function-valued team game](constrained-adaptive-dynamics-of-the-function-valued-team-game.md)

## Proof depends on

None.

## Expansion

By bilinearity, $\frac{d}{dt}E[\alpha_t,f_0]=E[A\alpha_t,f_0]$. When the MCA constraint is slack, $A=\nabla E$, and an integration by parts gives $E[\nabla E(\alpha_t),f_0]=\langle\nabla E(\alpha_t),\nabla E(f_0)\rangle$. At $t=0$ this is $\|\nabla E(f_0)\|^2>0$ unless $\nabla E(f_0)\equiv0$, i.e. unless $f_0=0$; since $E[f_0,f_0]=0$, the payoff becomes positive. On the boundary $\mathrm{MCA}=\tfrac12$, the derivative at $t=0$ is $\langle A f_0,\nabla E(f_0)\rangle=\|\nabla E(f_0)\|^2-\langle x-\tfrac12,\nabla E(f_0)\rangle^2/\|x-\tfrac12\|^2\ge0$ by Cauchy–Schwarz. Equality holds only if $\nabla E(f_0)$ is proportional to $x-\tfrac12$, which forces $f_0$ to be constant.

## Sources

- Carl-Joar Karlsson, Philip Gerlee and Julie Rowlett, "An adaptive dynamics framework for microbial ecology and evolution", Scientific Reports 15 (2025), 24307, <https://doi.org/10.1038/s41598-025-08636-5>; numbering as in arXiv:2401.17090: Lemma 3.9.
