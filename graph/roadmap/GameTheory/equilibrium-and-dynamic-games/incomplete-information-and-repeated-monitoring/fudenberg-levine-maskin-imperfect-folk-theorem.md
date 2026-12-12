# Fudenberg–Levine–Maskin folk theorem with imperfect public monitoring

The classical folk theorem says that, with perfectly observed actions and patient players, every feasible and strictly individually rational payoff vector is an equilibrium payoff of the repeated game. Fudenberg, Levine and Maskin (1994) extended this to repeated games in which players see only a public signal whose distribution depends on the action profile. When the signals statistically distinguish each player's deviations and distinguish deviations by different players, every payoff vector in the interior of the feasible strictly individually rational set is a perfect public equilibrium payoff for discount factors close to one.

## Statement

Consider a finite stage game with public signals $Y$, signal distributions $\pi(\cdot\mid a)$ and ex post payoffs $r_i(a_i,y)$, played repeatedly with discount factor $\delta$, and let $E(\delta)$ be the set of perfect public equilibrium payoff vectors. Suppose that

1. every pure action profile has individual full rank for every player;
2. for every pair of players $i\ne j$ there is a mixed action profile that has pairwise full rank for $i$ and $j$;
3. the set $V^{\ast}$ of feasible strictly individually rational payoff vectors has dimension $n$, the number of players.

Then for every closed convex set $W$ contained in the interior of $V^{\ast}$, with nonempty interior and smooth boundary, there is $\underline{\delta}\lt 1$ such that

$$
W\subseteq E(\delta)\quad\text{for every }\delta\in(\underline{\delta},1).
$$

In particular every payoff vector in the interior of $V^{\ast}$ belongs to $E(\delta)$ for all $\delta$ sufficiently close to $1$.

## Depends on

- [Bayesian type spaces and public monitoring](bayesian-type-spaces-and-public-monitoring.md)
- [Existence of mixed Nash equilibria in finite games](../../noncooperative-games/nash-s-theorem/exists-is-mixed-nash.md)

## Proof depends on

- [Bayesian type spaces and public monitoring](bayesian-type-spaces-and-public-monitoring.md)
- [Hahn–Banach theorem for real sublinear functionals](../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-real-sublinear.md)

## Expansion

- Self-generation: a bounded set $W$ with $W\subseteq B(W,\delta)$, where $B(W,\delta)$ is the set of payoffs enforceable by a stage action profile and continuation payoffs in $W$ depending only on the signal, satisfies $W\subseteq E(\delta)$.
- Local self-generation: if every point of a compact convex $W$ has a neighborhood $U$ with $U\cap W\subseteq B(W,\delta_U)$, then $W\subseteq E(\delta)$ for all $\delta$ close to $1$.
- Enforceability on hyperplanes: individual full rank lets continuation payoffs deter each player's deviations, and pairwise full rank lets them do so while keeping the continuation payoffs on any given hyperplane with normal having at least two nonzero coordinates; coordinate directions are handled by the minmax profiles.
- Separation: for each boundary point of a smooth $W$ use the supporting hyperplane, obtained from the Hahn–Banach theorem, to decompose the point into a stage payoff and continuation payoffs inside $W$.

## Sources

- Drew Fudenberg, David Levine, and Eric Maskin, "The Folk Theorem with Imperfect Public Information", *Econometrica* 62(5):997–1039, 1994, [doi:10.2307/2951505](https://doi.org/10.2307/2951505).
