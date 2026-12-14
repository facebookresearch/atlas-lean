# Computing the diameter needs $\Omega(n/B)$ rounds of CONGEST$(B)$, even at diameter five

Every randomized algorithm with small constant error that computes the exact diameter of an $n$-node network with $B$-bit messages needs $\Omega(n/B)$ rounds, that is $\Omega(n/\log n)$ rounds of CONGEST, even on networks of diameter at most $5$; the proof reduces two-party set disjointness to deciding whether the diameter is $4$ or $5$.

**Theorem (Frischknecht, Holzer and Wattenhofer, 2012).** Consider a synchronous network given by an undirected graph $G = (V, E)$ with $n$ nodes, whose processors have unbounded computational power, distinct identifiers from a range polynomial in $n$, and initial knowledge only of themselves and their neighbours; in every round each node may send $B$ bits over each of its edges (the CONGEST$(B)$ model, CONGEST for $B = O(\log n)$). The diameter is $D = \max_{u, v} d(u, v)$, with $d$ the hop distance. For every $n \ge 10$, every $B \ge 1$ and every sufficiently small constant $\varepsilon > 0$, every distributed randomized algorithm (public randomness allowed) that computes the exact diameter with error probability less than $\varepsilon$ requires

$$
\Omega\!\left(\frac{n}{B}\right) \text{ rounds}
$$

on some $n$-node graph of diameter at most $5$. The bound already holds for deciding whether the diameter is less than $5$, on the source's family of graphs, each of diameter at most $5$; it does not say that every graph of diameter $5$ is hard. Computing the diameter means that every node outputs $D$; in the proof, two players with shared public coins simulate the algorithm on a graph built from their inputs to set disjointness, and the output of a designated node decides disjointness, each simulated round costs $O(nB)$ bits across a cut of $\Theta(n)$ edges, and the bound follows from the $\Omega(n^2)$-bit randomized communication complexity of disjointness on $\Theta(n^2)$-bit inputs.

## Expansion

For sets $a, b$ over a universe of $k(n)^2$ elements with $k(n) = \lfloor n/10 \rfloor$ (Alice holds $a$, Bob holds $b$), the proof builds an $n$-node graph $G_{a,b}$ of diameter at most $5$ consisting of a part determined by $a$, a part determined by $b$, and a fixed set of $O(n)$ edges between them; $G_{a,b}$ has diameter $4$ if $a$ and $b$ are disjoint and $5$ otherwise. A $T$-round distributed algorithm is simulated by the two players, who exchange only the messages crossing the cut, so it yields a protocol for set disjointness with $O(T \cdot n \cdot B)$ bits. The randomized communication complexity of disjointness on $k(n)^2 = \Theta(n^2)$ elements is $\Omega(n^2)$, which forces $T = \Omega(n/B)$.

Key unstated prerequisites needed before this node is ready for formalization:

- The simulation theorem relating round complexity of a function on graphs that split along a cut to the two-party communication complexity of the induced function.
- The randomized (public-coin, bounded-error) communication lower bound $\Omega(k)$ for set disjointness on $k$ elements.
- The construction of $G_{a,b}$ and the verification that its diameter is $4$ or $5$ according to whether $a$ and $b$ are disjoint.

## Depends on

- [The CONGEST model of distributed computing](../../local-distributed-algorithms/deterministic-network-decomposition/the-congest-model.md)

## Proof depends on

- [The CONGEST model of distributed computing](../../local-distributed-algorithms/deterministic-network-decomposition/the-congest-model.md)
- [Randomized communication complexity of disjointness](../../../../TheoryOfComputation/communication-complexity/randomized-communication-protocols/rand-complexity-disj-fn-ge.md)

## Sources

- Silvio Frischknecht, Stephan Holzer and Roger Wattenhofer, "Networks Cannot Compute Their Diameter in Sublinear Time", *Proceedings of the Twenty-Third Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2012)*, 2012, 1150–1162, [https://doi.org/10.1137/1.9781611973099.91](https://doi.org/10.1137/1.9781611973099.91) (main theorem, stated in the abstract as an $\tilde\Omega(n)$ lower bound valid even for constant diameter).
- Silvio Frischknecht, Stephan Holzer and Roger Wattenhofer, "Networks Cannot Compute Their Diameter in Sublinear Time", authors' extended version, [https://tik-old.ee.ethz.ch/file/9760424efc65482a92becb44265a76d8/SODA2012.pdf](https://tik-old.ee.ethz.ch/file/9760424efc65482a92becb44265a76d8/SODA2012.pdf) (Section 2 for the model and Definitions 2.1–2.5; Theorem 2.1; Theorem 4.1; Theorem 5.1, Lemma 5.1 and Theorem 5.2 for the diameter bound; numbering may differ from the proceedings).
