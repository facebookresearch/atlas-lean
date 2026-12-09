# Bounded Flipper wins imply monadic stability

Suppose that for every $r\in\mathbb N$ there is a $k\in\mathbb N$ such that Flipper can win the radius-$r$ game within $k$ rounds on every nonempty graph in a class $\mathcal C$. Then $\mathcal C$ is monadically stable. In contrapositive form, for a class that is not monadically stable there is **one fixed radius** at which, for every proposed round bound, some nonempty graph in the class admits no Flipper strategy meeting that bound.

A semi-induced half-graph of order $n$ has two disjoint sequences of vertices $a_1,\ldots,a_n$ and $b_1,\ldots,b_n$ with $a_i b_j$ an edge exactly when $i<j$; edges within either sequence do not matter. Arbitrarily large such half-graphs witness instability of the edge relation. This is one obstruction, not the whole converse: a first-order formula in a unary expansion, rather than adjacency itself, can witness instability.

## Depends on

- [The Flipper game at fixed radius](radius-flipper-game.md)
- [Monadic stability of a graph class](../monadically-stable-and-monadically-dependent-classes.md)

## Proof depends on

- [Flip-flatness characterizes monadic stability](flip-flatness-and-stability.md)

## Expansion

Separate the two conclusions of Theorem 5, (6) to (2): stability of the edge relation and monadic dependence for existential formulas with two free variables. Describe how the obstructions yield long Localizer plays. To pass from (2) to full monadic stability, supply the implications through pattern-freeness, separation, the confining game and flip-flatness in Figure 2; excluding half-graphs alone does not make that passage.

## Sources

- Gajarský et al., “Flipper Games for Monadically Stable Graph Classes,” ICALP 2023, doi:10.4230/LIPIcs.ICALP.2023.128, Theorem 4, p. 128:4; Theorem 5, pp. 128:5–6; §2, “Stability and dependence,” p. 128:7; §3, Figure 2 and the discussion of (6) to (2), p. 128:9.
