# The diamond principle implies the continuum hypothesis

If the [diamond principle](../diamond-principle/diamond-principle.md) holds at $\aleph_1$, that is, if there is a sequence $\langle A_\alpha : \alpha < \omega_1 \rangle$ with $A_\alpha \subseteq \alpha$ such that $\{\alpha < \omega_1 : A \cap \alpha = A_\alpha\}$ is stationary in $\omega_1$ for every $A \subseteq \omega_1$, then the [continuum hypothesis](../../cardinal-arithmetic/continuum-hypothesis/continuum-hypothesis.md) $2^{\aleph_0} = \aleph_1$ holds.

Proof: for $A \subseteq \omega$ the stationary set $\{\alpha < \omega_1 : A \cap \alpha = A_\alpha\}$ is unbounded, so it has a member $\alpha \ge \omega$, and then $A = A \cap \alpha = A_\alpha$. Hence every subset of $\omega$ is one of the $\aleph_1$ sets $A_\alpha$, and $2^{\aleph_0} \le \aleph_1$. By Cantor's theorem $2^{\aleph_0} > \aleph_0$, so $2^{\aleph_0} \ge \aleph_1$ and equality holds.

## Depends on

- [Diamond principle](../diamond-principle/diamond-principle.md)
- [Continuum hypothesis](../../cardinal-arithmetic/continuum-hypothesis/continuum-hypothesis.md)

## Proof depends on

- [Cantor's theorem: no surjection from a set onto its power set](../../sets-functions-relations/functions-composition-and-inverses/cantor-power-set.md), for $2^{\aleph_0} \ge \aleph_1$

## Sources

- J. D. Monk, *Notes on Set Theory*, lecture notes, University of Colorado Boulder, edition of July 22, 2024, <http://euclid.colorado.edu/~monkd/full.pdf>: Chapter 23, the definition of $\Diamond$ and Theorem 23.13 with its proof.
