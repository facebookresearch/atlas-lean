# Non-constant boundary data never become constant

Whether the constrained adaptive dynamics of the function-valued team game, started from a non-constant function on the constraint boundary MCA = 1/2, can reach a constant function after a finite time.

**Setting.** In the function-valued team game, a strategy is $f:[0,1]\to[0,\infty)$ with $\int_0^1f>0$ and mean competitive ability $\mathrm{MCA}(f)=\int_0^1xf/\int_0^1f\le\tfrac12$. The payoff is $E[f,g]=\int_0^1f(x)\big(\int_0^xg-\int_x^1g\big)dx$, and the same formulas define $\mathrm{MCA}$ and $E$ for other bounded measurable functions. The selection gradient is $\nabla E(f)(x)=\int_0^xf-\int_x^1f$. The constrained selection gradient is $Af=\nabla E(f)$ when $\mathrm{MCA}(f)<\tfrac12$. Whenever $\mathrm{MCA}(f)\ge\tfrac12$, it is $Af=\nabla E(f)-12\langle x-\tfrac12,\nabla E(f)\rangle\,(x-\tfrac12)$, the selection gradient with its component along $x-\tfrac12$ removed. Here $\langle\cdot,\cdot\rangle$ is the inner product of $L^2[0,1]$ and $12=1/\|x-\tfrac12\|^2$. Let $\alpha_t$ solve the constrained adaptive dynamics $\dot\alpha=A\alpha$, $\alpha_0=f_0$.

**Proposition.** Let $f_0$ be nonnegative, bounded and measurable. Under the constrained adaptive dynamics, a non-constant initial condition with $\mathrm{MCA}(f_0)=\tfrac12$ never reaches a constant function in finite time.

## Depends on

- [Constrained adaptive dynamics of the function-valued team game](constrained-adaptive-dynamics-of-the-function-valued-team-game.md)

## Proof depends on

- [Evolved strategy defeats a non-constant resident](evolved-strategy-defeats-a-non-constant-resident.md)

## Expansion

Time reversal from the uniform equilibrium shows that there are admissible strategies with $\mathrm{MCA}<\tfrac12$ that evolve to the equilibrium in finite time.

## Sources

- Carl-Joar Karlsson, Philip Gerlee and Julie Rowlett, "An adaptive dynamics framework for microbial ecology and evolution", Scientific Reports 15 (2025), 24307, <https://doi.org/10.1038/s41598-025-08636-5>; numbering as in arXiv:2401.17090: Proposition 3.10; Section 3.5, "Evolution towards the equilibrium", for the time reversal under Expansion.
