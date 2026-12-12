# Chakraborty–Harbaugh persuasion by cheap talk

Even a sender whose preferences do not depend on the state can communicate credibly when the state is multidimensional, by splitting the state space along a hyperplane that leaves her indifferent between the two induced actions.

**Setting.** The state $\theta\in\mathbb R^N$, $N\ge2$, has a density, satisfies $\mathbb E\|\theta\|<\infty$, and has support with interior containing a point $z$. The receiver's action after message $m$ is $\mathbb E[\theta\mid m]$. The sender's payoff $U:\mathbb R^N\to\mathbb R$ is continuous and state-independent.

**Theorem (Chakraborty and Harbaugh 2010).** There is a unit vector $s$ such that, with $H^\pm=\{\theta:\pm\langle s,\theta-z\rangle>0\}$ and $c^\pm=\mathbb E[\theta\mid H^\pm]$,

$$
U(c^+)=U(c^-),
$$

so the strategy sending "$+$" on $H^+$ and "$-$" on $H^-$ is an influential equilibrium. If $U$ is quasiconvex, the sender's equilibrium payoff is at least $U(\mathbb E\theta)$.

**Proof.** The map $g(s)=U(c^+(s))-U(c^+(-s))$ is continuous and odd on the connected sphere $S^{N-1}$, hence vanishes somewhere. The prior mean is a convex combination of $c^+$ and $c^-$, so quasiconvexity gives $U(\mathbb E\theta)\le\max\{U(c^+),U(c^-)\}$.

**Remark.** With more messages, the Borsuk–Ulam theorem yields indifference across several cells.

## Depends on

- [Sender–receiver cheap-talk game](sender-receiver-cheap-talk-game.md)

## Proof depends on

- [Sender–receiver cheap-talk game](sender-receiver-cheap-talk-game.md)

## Sources

- [Chakraborty, A. and Harbaugh, R. (2010). Persuasion by Cheap Talk. American Economic Review 100, 2361–2382](https://doi.org/10.1257/aer.100.5.2361)
