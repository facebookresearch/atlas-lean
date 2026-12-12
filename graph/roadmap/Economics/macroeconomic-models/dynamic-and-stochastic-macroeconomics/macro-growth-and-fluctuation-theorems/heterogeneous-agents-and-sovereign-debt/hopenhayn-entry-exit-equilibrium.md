# Hopenhayn stationary industry equilibrium

In a competitive industry with persistent firm-level productivity shocks, a sunk entry cost and a fixed operating cost, a stationary equilibrium with entry and exit exists and is unique; firms exit below a reservation productivity and the firm distribution is invariant.

**Setting.** Productivity $\varphi\in[0,1]$ follows a Markov kernel $F(\varphi'\mid\varphi)$, continuous and strictly decreasing in $\varphi$ in the first-order stochastic sense (higher $\varphi$ gives stochastically higher $\varphi'$). At output price $p>0$ an incumbent earns $\pi(\varphi,p)-c_f$, with $\pi$ continuous and strictly increasing in $\varphi$ and $p$ and fixed cost $c_f>0$; firms discount at $\beta\in(0,1)$. Entrants pay $c_e>0$ and draw $\varphi$ from a distribution $\nu$. Demand $D(p)$ is continuous and strictly decreasing. The value $V(\varphi,p)$ solves $V=\pi-c_f+\beta\max\{0,\int V(\varphi',p)F(d\varphi'\mid\varphi)\}$. A stationary equilibrium is a price $p^*$, exit threshold $x^*$, entry mass $M^*>0$ and measure $\mu^*$ with free entry $\int V(\varphi,p^*)\nu(d\varphi)=c_e$, exit iff $\varphi<x^*$, market clearing, and $\mu^*$ invariant under the incumbents' law of motion plus entry, as defined via the [Adjoint Markov operator on distributions](../dynamic-programming-and-optimal-growth/adjoint-markov-operator-on-distributions.md).

**Theorem (Hopenhayn 1992).** Suppose the free-entry condition has a solution $p^*$, entrants have finite expected operating lifetimes under its exit policy, and the per-unit-entry invariant stock supplies finite strictly positive output at $p^*$ with strictly positive market demand. With a single exit policy fixed at indifference, these conditions yield a unique finite stationary equilibrium with positive entry. Exit follows the reservation rule $\varphi<x^*$, and $\mu^*=M^*\hat\mu$ for a unique invariant measure $\hat\mu$ per unit of entry.

## Expansion

- The Bellman operator is a contraction; monotonicity of $\pi$ and $F$ makes $V$ increasing in $\varphi$ and $p$, giving the reservation rule $x(p)$, decreasing in $p$.
- Free entry pins $p^*$ uniquely because $\int V(\cdot,p)d\nu$ is strictly increasing in $p$.
- Given $x^*$, the measure solving $\mu=T_{x^*}\mu+M\nu$ is $M(I-T_{x^*})^{-1}\nu$, linear in $M$; market clearing determines $M^*$ uniquely.

## Depends on

- [Adjoint Markov operator on distributions](../dynamic-programming-and-optimal-growth/adjoint-markov-operator-on-distributions.md)

## Proof depends on

- [Adjoint Markov operator on distributions](../dynamic-programming-and-optimal-growth/adjoint-markov-operator-on-distributions.md)
- [Bellman fixed point and the principle of optimality](../../recursive-dynamic-programming/bellman-fixed-point-and-principle-of-optimality.md)

## Sources

- [Hopenhayn (1992), Entry, Exit, and Firm Dynamics in Long Run Equilibrium, Econometrica 60(5), 1127-1150](https://doi.org/10.2307/2951541)
