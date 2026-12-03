# Domain invariance for initial data in a maximal monotone domain

For x∈D(A) and t≥0, S(t)x∈D(A) and ||A^0(S(t)x)||≤||a0|| for every a0∈A(x).

## Proof sketch

At each fixed positive t, the right Euler endpoints v_h(t) converge strongly to S(t)x and the graph slopes a_h(t) have norm at most ||a0||. A weakly convergent subnet exists in that bounded Hilbert ball. The bounded strong-weak graph-closure lemma gives a graph element above S(t)x with that norm bound. The minimal section has no larger norm. The zero-time assertion is the hypothesis x∈D(A).

## Depends on

- [A maximal monotone graph generates a nonlinear contraction semigroup](../implicit-euler/maximal-monotone-nonlinear-semigroup.md)
- [The minimal-norm section of a maximal monotone relation](../../resolvents-and-yosida-approximations/minimal-norm-monotone-section.md)

## Proof depends on

- [Contraction and step bounds for implicit Euler iterates](../implicit-euler/implicit-euler-step-and-initial-bounds.md)
- [Bounded Hilbert nets have weak cluster limits](bounded-hilbert-net-weak-cluster.md)
- [Bounded strong-weak limits stay in a maximal monotone graph](../../graphs-and-maximality/bounded-strong-weak-graph-closedness.md)

## Sources

- Patrick L. Combettes, Monotone operator theory in convex optimization, Mathematical Programming170(2018),177–206, DOI10.1007/s10107-018-1303-3 — [source edition](https://doi.org/10.1007/s10107-018-1303-3), §1 equations(1.6)–(1.8) and Theorem1.2, printed p.179; read graph/maximality/resolvent inputs to the explicit strong-evolution deduction.
