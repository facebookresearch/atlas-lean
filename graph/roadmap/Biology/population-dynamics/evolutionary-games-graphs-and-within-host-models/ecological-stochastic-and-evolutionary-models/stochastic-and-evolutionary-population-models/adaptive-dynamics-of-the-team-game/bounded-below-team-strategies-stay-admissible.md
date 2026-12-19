# Bounded-below team strategies stay admissible

Whether the constrained adaptive dynamics of the function-valued team game, started from a strategy bounded away from zero, stays among admissible strategies (nonnegative functions with positive mass and MCA at most 1/2) for a short time.

**Setting.** In the function-valued team game, a strategy (an admissible strategy) is $f:[0,1]\to[0,\infty)$ with $\int_0^1f>0$ and mean competitive ability $\mathrm{MCA}(f)=\int_0^1xf/\int_0^1f\le\tfrac12$; the same formula defines $\mathrm{MCA}$ for other bounded measurable functions. The selection gradient is $\nabla E(f)(x)=\int_0^xf-\int_x^1f$. The constrained selection gradient is $Af=\nabla E(f)$ when $\mathrm{MCA}(f)<\tfrac12$. Whenever $\mathrm{MCA}(f)\ge\tfrac12$, it is $Af=\nabla E(f)-12\langle x-\tfrac12,\nabla E(f)\rangle\,(x-\tfrac12)$, the selection gradient with its component along $x-\tfrac12$ removed. Here $\langle\cdot,\cdot\rangle$ is the inner product of $L^2[0,1]$ and $12=1/\|x-\tfrac12\|^2$. Let $\alpha_t$ solve the constrained adaptive dynamics $\dot\alpha=A\alpha$, $\alpha_0=f_0$, and call $\alpha_t$ the evolved strategy.

**Theorem.** Let $f_0$ be a bounded measurable strategy. If moreover $f_0\ge K>0$, the evolved strategy is still an admissible strategy for small $t$: there is $T>0$ such that $\alpha_t$ is a strategy for every $t\in[0,T]$.

Without the lower bound $f_0\ge K$, the flow can leave the strategy space at once. For instance, take $f_0(x)=1-x/r$ on $[0,r]$ and $a(x-r)$ on $[r,1]$, with $\tfrac12<r<1$ and $a$ chosen so that $\mathrm{MCA}(f_0)=\tfrac12$. The constrained gradient is negative at $x=r$, where $f_0(r)=0$.

## Depends on

- [Constrained adaptive dynamics of the function-valued team game](constrained-adaptive-dynamics-of-the-function-valued-team-game.md)

## Proof depends on

None.

## Sources

- Carl-Joar Karlsson, Philip Gerlee and Julie Rowlett, "An adaptive dynamics framework for microbial ecology and evolution", Scientific Reports 15 (2025), 24307, <https://doi.org/10.1038/s41598-025-08636-5>; numbering as in arXiv:2401.17090: Theorem 3.11 (Section 3.4), for the theorem; the example (34) after Corollary 3.12, also in Section 3.4, only for the initial condition without the lower bound.
