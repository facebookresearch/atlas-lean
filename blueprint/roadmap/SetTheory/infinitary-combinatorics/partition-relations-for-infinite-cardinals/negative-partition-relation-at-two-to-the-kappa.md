# No homogeneous set of size $\kappa^+$ for a colouring of pairs from $2^\kappa$

For every infinite cardinal $\kappa$, $2^\kappa \not\to (\kappa^+, \kappa^+)^2$: there is a colouring of the two-element subsets of $2^\kappa$ with two colours that has no homogeneous set of cardinality $\kappa^+$. Consequently $\kappa^+ \not\to (\kappa^+, \kappa^+)^2$; for $\kappa = \aleph_0$, $\aleph_1 \not\to (\aleph_1)^2_2$, so the analogue of Ramsey's theorem for pairs fails at $\aleph_1$.

The colouring compares a well-order with the lexicographic order: enumerate the functions from $\kappa$ to $2$ without repetition as $\langle f_\alpha : \alpha < 2^\kappa \rangle$ and give $\{\alpha, \beta\}$ with $\alpha < \beta$ colour $0$ if $f_\alpha$ precedes $f_\beta$ lexicographically and colour $1$ otherwise. A homogeneous set of size $\kappa^+$ would give a strictly monotone sequence of length $\kappa^+$ in the lexicographic order of ${}^\kappa 2$, which does not exist.

## Expansion

Statement prerequisites:

- [Partition relation for cardinals](partition-relation.md)

Proof prerequisites:

- [Cantor's theorem: no surjection from a set onto its power set](../../sets-functions-relations/functions-composition-and-inverses/cantor-power-set.md), for $\kappa^+ \le 2^\kappa$ in the consequence $\kappa^+ \not\to (\kappa^+, \kappa^+)^2$

## Sources

- J. D. Monk, *Notes on Set Theory*, lecture notes, University of Colorado Boulder, edition of July 22, 2024, <http://euclid.colorado.edu/~monkd/full.pdf>: Chapter 24, Theorem 24.5 with its proof (using Theorem 21.5 on monotone sequences in lexicographic orders) and Corollary 24.6.
