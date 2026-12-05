# Stationary sets of ordinals of a fixed cofinality

Let $\delta$ be an ordinal and let $\kappa$ be an infinite regular cardinal with $\kappa < \operatorname{cf}(\delta)$, so that $\delta$ is a limit ordinal of uncountable cofinality. Then the set $E^\delta_\kappa = \{\beta < \delta : \operatorname{cf}(\beta) = \kappa\}$ is [stationary](is-stationary.md) in the well-order of the ordinals below $\delta$: it meets every [club set](is-club.md) of that order. The ordinal $\delta$ need not be a regular cardinal.

In particular, for regular cardinals $\mu < \kappa < \lambda$ with $\mu$ infinite, the sets $E^\lambda_\mu$ and $E^\lambda_\kappa$ are disjoint stationary subsets of $\lambda$; for example $E^{\omega_2}_{\omega}$ and $E^{\omega_2}_{\omega_1}$ are disjoint stationary subsets of $\omega_2$.

Monk's proof enumerates a club $C$ of $\delta$ by a strictly increasing continuous map $g$ from $\operatorname{cf}(\delta)$ into $C$ with range cofinal in $\delta$; then $g(\kappa)$ lies in $C$ and has cofinality $\kappa$.

## Sources

- J. D. Monk, *Notes on Set Theory*, lecture notes, University of Colorado Boulder, edition of July 22, 2024, <http://euclid.colorado.edu/~monkd/full.pdf>: Chapter 23, Proposition 23.8 and its proof.
- P. Koepke, *Set Theory*, lecture notes, University of Bonn, winter semester 2018/19, <https://www.math.uni-bonn.de/ag/logik/teaching/2018WS/set_theory/current_scriptum.pdf>: Section 16, Lemma 147 and the remark after it on the disjoint stationary subsets $E^{\aleph_2}_{\omega}$ and $E^{\aleph_2}_{\omega_1}$ of $\aleph_2$.
