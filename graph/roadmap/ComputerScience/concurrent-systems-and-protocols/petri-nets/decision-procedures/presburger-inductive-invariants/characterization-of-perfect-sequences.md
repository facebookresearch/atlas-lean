# Characterization of perfect marked reachability graph sequences

A [marked reachability graph sequence](marked-reachability-graph-sequences.md) is perfect if and only if it satisfies the [large solution condition](characteristic-system-of-a-reachability-graph-sequence.md) and each of its marked reachability graphs satisfies the input and output loop conditions.

The condition on the right is the source's statement of Lambert's original definition of perfect sequences, so the two definitions agree. The proof uses three steps that the source proves along the way:

- a marked reachability graph $(m, x, G, x', m')$ satisfies the input loop condition if and only if some cycle $x \xrightarrow{w}_G x$ and some extended configuration $y$ satisfy $m \xrightarrow{w} y$ and $y[i] > m[i]$ for every $i$ with $m[i] < x[i]$, and symmetrically for the output loop condition (Lemmas 3.3 and 3.4);
- continuity: if $x \xrightarrow{w} z$ for some $z$, then some $c$ gives $y \xrightarrow{w} z'$, for some $z'$, from every extended configuration $y$ with $y[i] \ge c$ where $x[i] = \top$ and $y[i] = x[i]$ elsewhere, and symmetrically for words leading to a given extended configuration (Lemma A.1);
- for the converse direction, accepted sequences built from a solution of the characteristic system, a solution of the homogeneous system and the cycles of the loop conditions, iterated $c$ times (Lemmas A.3 to A.7).

## Depends on

- [Marked reachability graph sequences](marked-reachability-graph-sequences.md)
- [Characteristic system, large solution condition and loop conditions](characteristic-system-of-a-reachability-graph-sequence.md)

## Proof depends on

- [The large solution condition by integer and rational solutions](large-solution-condition-by-integer-and-rational-solutions.md)
- [Euler's lemma for flows on a strongly connected graph](euler-s-lemma-for-flows-on-a-strongly-connected-graph.md)

## Sources

- J. Leroux, "The general vector addition system reachability problem by Presburger inductive invariants", *Logical Methods in Computer Science* 6(3:22), 2010, <https://arxiv.org/abs/1009.1076>, Proposition 3.6, p. 8, proved in Appendix A (Lemmas A.1 to A.7), pp. 22–25, with Lemmas 3.3 and 3.4, pp. 5–6; the source attributes the original definition of perfect sequences to Lambert (1992).
