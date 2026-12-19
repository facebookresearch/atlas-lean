# Only constant team strategies are stationary

Which functions the constrained adaptive dynamics of the function-valued team game leaves unchanged, i.e. what its stationary points are, and how they relate to the equilibrium strategies of the game.

**Setting.** In the function-valued team game, a strategy is $f:[0,1]\to[0,\infty)$ with $\int_0^1f>0$ and mean competitive ability $\mathrm{MCA}(f)=\int_0^1xf/\int_0^1f\le\tfrac12$; the same formula defines $\mathrm{MCA}$ for other functions in $L^p[0,1]$. The selection gradient is $\nabla E(f)(x)=\int_0^xf-\int_x^1f$. The constrained selection gradient is $Af=\nabla E(f)$ when $\mathrm{MCA}(f)<\tfrac12$. Whenever $\mathrm{MCA}(f)\ge\tfrac12$, it is $Af=\nabla E(f)-12\langle x-\tfrac12,\nabla E(f)\rangle\,(x-\tfrac12)$, the selection gradient with its component along $x-\tfrac12$ removed. Here $\langle\cdot,\cdot\rangle$ is the inner product of $L^2[0,1]$ and $12=1/\|x-\tfrac12\|^2$. The constrained adaptive dynamics is $\dot\alpha=A\alpha$. It displaces a function $f$ when it moves it, $Af\ne0$; a function it does not displace, $Af=0$, is a stationary point. The equilibrium strategies of the team game are the constant strategies.

**Proposition.** Only the constant (equilibrium) strategies are not displaced this way: for $f\in L^p[0,1]$, $1\le p\le\infty$, $Af=0$ holds only when $f$ is constant, and among strategies the stationary points are exactly the equilibrium strategies.

## Depends on

- [Constrained adaptive dynamics of the function-valued team game](constrained-adaptive-dynamics-of-the-function-valued-team-game.md)

## Proof depends on

None.

## Sources

- Carl-Joar Karlsson, Philip Gerlee and Julie Rowlett, "An adaptive dynamics framework for microbial ecology and evolution", Scientific Reports 15 (2025), 24307, <https://doi.org/10.1038/s41598-025-08636-5>; numbering as in arXiv:2401.17090: Proposition 3.6; Theorem 2.2 for the equilibrium strategies of the team game being the constant strategies.
