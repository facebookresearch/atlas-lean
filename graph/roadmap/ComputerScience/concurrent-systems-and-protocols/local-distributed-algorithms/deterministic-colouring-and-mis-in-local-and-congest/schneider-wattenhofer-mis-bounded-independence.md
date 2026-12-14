# Schneider–Wattenhofer maximal independent set in $O(\log^* n)$ rounds on bounded-independence graphs

On graphs where every $r$-hop neighbourhood contains at most $f(r)$ independent nodes, a deterministic synchronous algorithm with $O(\log n)$-bit messages and no knowledge of $n$ computes a maximal independent set in $O(f(f(2)+3)\log^* n)$ rounds, which is $O(\log^* n)$ when $f$ is fixed.

**Theorem (Schneider and Wattenhofer, 2010).** Let $G = (V, E)$ be a finite simple graph with $n$ nodes. For a node $v$ and $r \ge 0$ let $N^r(v)$ be the set of nodes at hop distance at least $1$ and at most $r$ from $v$ (so $v \notin N^r(v)$). A set $T \subseteq V$ is independent if no two nodes of $T$ are adjacent, and a maximal independent set (MIS) is an independent set $S$ such that every node outside $S$ has a neighbour in $S$. The graph is of bounded independence with bounding function $f \colon \mathbb{N} \to \mathbb{N}$ if, for every node $v$ and every $r \ge 0$, every independent set contained in $N^r(v)$ has at most $f(r)$ nodes; no polynomial growth of $f$ is required. The network operates in synchronous rounds with synchronous wake-up and without collisions: in each round every node can exchange one message of $O(\log n)$ bits with each neighbour. Every node has a distinct identifier, a nonnegative integer of at most $\lceil \log n \rceil + c$ bits for a constant $c$, compared as integers (bit positions numbered from the least significant bit $0$, shorter strings padded with leading zeros), and the algorithm is uniform: nodes do not know $n$. A node with no neighbours joins the independent set in the first round. Here $\log$ is the binary logarithm and $\log^*$ is defined by $\log^* 0 = \log^* 1 = \log^* 2 = 0$ and $\log^* n = 1 + \log^*(\log n)$ for $n > 2$.

Then there is a deterministic distributed algorithm (Algorithm MIS) that, on every bounded-independence graph with bounding function $f$, outputs a maximal independent set of $G$ within

$$
O\bigl(f(f(2) + 3)\,\log^* n\bigr)
$$

rounds (to be read as $O\bigl((f(f(2) + 3) + 1)(\log^* n + 1)\bigr)$, so that the bound is positive also for edgeless graphs, where $f \equiv 0$ is a valid bounding function), using messages of $O(\log n)$ bits. In particular, for any fixed bounding function $f$ (for example $f(r) \in O(r^2)$ for unit disk graphs and quasi unit disk graphs), the running time is $O(\log^* n)$.

## Expansion

Each node repeatedly takes part in competitions against its neighbours. In the first competition of a phase a node $v$ compares its identifier with the smallest identifier among its competing neighbours. If $v$ has no smaller competing neighbour, it obtains a special minimal result (the source's zero flag), which no other result beats. Otherwise its identifier is larger than that neighbour's, so at the highest bit position at which the two differ $v$ has a $1$ and the neighbour a $0$; this position, together with $v$'s bit there, is its result. (Comparing with an arbitrary smaller-or-larger neighbour would not work: with own identifier $001$ and neighbour $010$ there is no position where the own bit is $1$ and the neighbour's is $0$.) Later competitions apply the same rule to the previous results, normalized as in the source so that results of neighbours remain comparable, so the result of the $j$-th competition has $O(\log^{(j+1)} n)$ bits and after $\log^* n + O(1)$ competitions the results are constant-size. A node whose result is strictly smaller than all competing neighbours' results becomes a dominator and joins the MIS, and its neighbours become dominated; a node whose result ties for the minimum becomes a ruler, its neighbours become ruled, and it starts a new phase. Each competition takes three rounds of messages of size $O(\log n)$.

The analysis shows that dominators are independent (Lemma 1), that sets of nodes still competing shrink from phase to phase (Lemmas 4–7), and that within $O(\log^* n)$ rounds every node has a dominator within distance $f(2) + 3$ (Lemma 10). Since dominators are independent, at most $f(f(2) + 3)$ of them lie in $N^{f(2)+3}(v)$, and each costs $O(\log^* n)$ rounds of waiting at $v$, which gives the bound of Theorem 1.

Key unstated prerequisites needed before this node is ready for formalization:

- The class of bounded-independence graphs (Definition 1) and the hop-neighbourhoods $N^r(v)$, with the fact that unit disk graphs have $f(r) \in O(r^2)$.
- The iterated logarithm $\log^{(j)} n$ and $\log^* n$ (Definition 2), with the bit-length bound on the results of successive competitions.
- The state machine of Algorithm MIS (competitor, ruler, ruled, dominator, dominated) and the invariants of Lemmas 1 and 4–10.
- A synchronous message-passing round model with bounded message size and synchronous wake-up.

## Depends on

- [The CONGEST model of distributed computing](../deterministic-network-decomposition/the-congest-model.md)
- [Luby's maximal independent set algorithm](../luby-s-maximal-independent-set-algorithm.md)

## Proof depends on

- [The CONGEST model of distributed computing](../deterministic-network-decomposition/the-congest-model.md)
- [Luby's maximal independent set algorithm](../luby-s-maximal-independent-set-algorithm.md)

## Sources

- Johannes Schneider and Roger Wattenhofer, "An optimal maximal independent set algorithm for bounded-independence graphs", *Distributed Computing* 22(5–6), 2010, 349–361, [https://doi.org/10.1007/s00446-010-0097-1](https://doi.org/10.1007/s00446-010-0097-1) (Section 3, Definitions 1 and 2; Section 4, Algorithm MIS; Section 5.1, Lemma 10 and Theorem 1).
