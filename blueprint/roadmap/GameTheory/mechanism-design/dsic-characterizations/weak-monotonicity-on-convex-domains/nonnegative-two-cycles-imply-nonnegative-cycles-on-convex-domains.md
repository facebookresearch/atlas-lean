# Nonnegative two-cycles imply nonnegative cycles on convex domains

Let $D \subseteq \mathbb R^A$ be convex, $A$ finite, and $f : D \to A$ a surjective single player function. If the [outcome graph](outcome-graphs-of-social-choice-functions.md) of $f$ has the nonnegative two-cycle property, it has the nonnegative cycle property.

## Proof sketch

Since $A$ is finite one may pass to the closure of $D$ without changing the weights. The polyhedra $R_a = \{v : v(a) - v(b) \ge \delta_{ab} \text{ for all } b\}$ contain $f^{-1}(a)$, and by the two-cycle property any $v \in R_a \cap R_b$ has $v(a) - v(b) = \delta_{ab} = -\delta_{ba}$; so the sets $D_a = R_a \cap D$ are closed convex pieces covering $D$ with disjoint interiors. Along a path of outcomes whose consecutive pieces meet, the weight telescopes along points of the intersections; paths realized along a straight segment through $D$ all have the same weight $\rho_{bc}$, which is at most $\delta_{bc}$, and convexity and finiteness make every triangle of $\rho$-weights sum to zero. The triangle equality then gives every cycle zero $\rho$-weight, hence nonnegative weight, since $\rho \le \delta$.

## Depends on

- [Outcome graphs of social choice functions](outcome-graphs-of-social-choice-functions.md)

## Proof depends on

None.

## Sources

- Michael Saks and Lan Yu, "Weak Monotonicity Suffices for Truthfulness on Convex Domains", Proceedings of the 6th ACM Conference on Electronic Commerce (EC 2005), 286–293, doi:10.1145/1064009.1064040, Section 1.2, Theorem 4, with Sections 2–6, Proposition 5 through Theorem 18 (pp. 288–292).
