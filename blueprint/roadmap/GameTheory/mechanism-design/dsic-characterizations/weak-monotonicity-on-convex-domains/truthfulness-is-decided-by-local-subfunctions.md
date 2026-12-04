# Truthfulness is decided by local subfunctions

A [social choice function](outcome-graphs-of-social-choice-functions.md) is truthful if and only if every local subfunction is truthful. Consequently it is truthful if and only if every local subfunction has the nonnegative cycle property.

## Proof sketch

Truthfulness asks, for each player and each fixed report of the others, for payments depending on that player's own report that make truthful reporting optimal; this is exactly truthfulness of each local subfunction. For a single player function, payments exist exactly when the outcome graph has no negative cycle, which is [Rochet's cyclic monotonicity characterization](../implementable-rules-are-weakly-monotone-cyclic-monotonicity-characterizes-implem.md).

## Depends on

- [Outcome graphs of social choice functions](outcome-graphs-of-social-choice-functions.md)

## Proof depends on

- [Implementable rules are weakly monotone; cyclic monotonicity characterizes implementability](../implementable-rules-are-weakly-monotone-cyclic-monotonicity-characterizes-implem.md)

## Sources

- Michael Saks and Lan Yu, "Weak Monotonicity Suffices for Truthfulness on Convex Domains", Proceedings of the 6th ACM Conference on Electronic Commerce (EC 2005), 286–293, doi:10.1145/1064009.1064040, Section 1.1, Proposition 2, and Section 1.2, Lemma 3 (pp. 287–288).
