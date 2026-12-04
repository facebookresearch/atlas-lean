# Outcome graphs of social choice functions

A *social choice function* $f$ for players $P$ and outcomes $A$ maps each valuation matrix in its domain $D \subseteq \mathbb R^{P \times A}$, whose row $i$ is player $i$'s valuation of the outcomes, to an outcome; it is *truthful* if some payment function makes truthful reporting a dominant strategy for every player. A domain is *$i$-local* if its matrices agree outside row $i$, and $f$ restricted to such a domain is a *local subfunction*; viewing it as a function of row $i$ alone gives a *single player function* $f : D \to A$ with $D \subseteq \mathbb R^A$.

For a surjective single player function, the *outcome graph* $G_f$ has vertex set $A$ and one edge from $a$ to $b$ with weight

$$
\delta_{ab} = \inf \{ x(a) - x(b) : x \in f^{-1}(a) \},
$$

possibly $-\infty$. $f$ has the *nonnegative cycle property* if every directed cycle of $G_f$ has nonnegative weight, and the *nonnegative two-cycle property* if every cycle through two vertices does. A social choice function is *weakly monotone* if every local subfunction has the nonnegative two-cycle property, the condition of [weak monotonicity](../weak-monotonicity-and-cyclic-monotonicity-of-social-choice-rules.md).

## Depends on

- [Weak monotonicity and cyclic monotonicity of social choice rules](../weak-monotonicity-and-cyclic-monotonicity-of-social-choice-rules.md)

## Proof depends on

None.

## Sources

- Michael Saks and Lan Yu, "Weak Monotonicity Suffices for Truthfulness on Convex Domains", Proceedings of the 6th ACM Conference on Electronic Commerce (EC 2005), 286–293, doi:10.1145/1064009.1064040, Sections 1 and 1.2 (pp. 286–288).
