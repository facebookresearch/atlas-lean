# Euler's lemma for flows on a strongly connected graph

Let $G = (Q, \Sigma, T)$ be a strongly connected [graph](marked-reachability-graph-sequences.md), $q, q' \in Q$, and $\mu : T \to \mathbb{N}$ a function with $\mu(t) \ge 1$ for every $t \in T$ that satisfies the [Kirchhoff laws](characteristic-system-of-a-reachability-graph-sequence.md) of $(q, G, q')$. Then $\mu$ is the Parikh image of a path of $G$ from $q$ to $q'$: some path from $q$ to $q'$ uses each transition $t$ exactly $\mu(t)$ times.

## Depends on

- [Marked reachability graph sequences](marked-reachability-graph-sequences.md)
- [Characteristic system, large solution condition and loop conditions](characteristic-system-of-a-reachability-graph-sequence.md)

## Proof depends on

None.

## Sources

- J. Leroux, "The general vector addition system reachability problem by Presburger inductive invariants", *Logical Methods in Computer Science* 6(3:22), 2010, <https://arxiv.org/abs/1009.1076>, Section 3.2, the paragraph after the Kirchhoff laws ("Euler's Lemma"), p. 6; the source uses it in the proofs of Lemma 5.2 and of Lemmas A.3 and A.4.
- J. Bang-Jensen and G. Gutin, *Digraphs: Theory, Algorithms and Applications*, 2nd edition, Springer, 2009, Theorem 1.6.3 (Euler's theorem: a directed multigraph has a closed trail through every arc exactly once if and only if it is connected after isolated vertices are discarded and every vertex has equal in-degree and out-degree), read in the authors' copy of 15 August 2007, <http://www.cs.rhul.ac.uk/books/dbook/main.pdf>, p. 21; numbering of that copy.
