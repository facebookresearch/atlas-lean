# Total progeny is the first empty queue in forest exploration

Take the labelled $k$-ancestor forest and the padded sequence $(X_i)$ in [independent offspring in breadth-first forest exploration](offspring-law-under-forest-exploration.md), with $k\ge1$. Write $\tau\in\mathbb N\cup\{\infty\}$ for the total number of vertices of the forest. Define the integer-valued walk for all $n\ge0$ by

$$
S_0=k,\qquad S_n=k+\sum_{i=1}^n(X_i-1).
$$

For $n<\tau$, $S_n$ counts the discovered but not yet explored vertices and is positive. If $\tau<\infty$, then $S_\tau=0$. Consequently, on the same probability space as the forest and the padded sequence,

$$
\tau=\inf\{n\ge1:S_n=0\},\qquad \inf\varnothing=\infty.
$$

No queue-size interpretation is asserted for the walk after its first zero. With $k=1$, the law $\nu=\delta_0$ gives a first zero at $1$, while $\nu=\delta_1$ gives a walk constantly equal to $1$ and an infinite forest.

## Depends on

- [Independent offspring in breadth-first forest exploration](offspring-law-under-forest-exploration.md)

## Expansion

- While the queue is nonempty, one vertex leaves and its $X_i$ children enter; hence after processing $i$ vertices the queue length has changed by $X_i-1$. Induct through and including the first empty queue, if it exists.
- Prove that an empty queue means there are no remaining vertices. For any unprocessed vertex take the first unprocessed vertex on the path from its root to it; that vertex is either an unprocessed root or a child of a processed vertex, so it is in the queue. Conversely, a nonempty queue supplies an unprocessed vertex. Every generation is finite, so exploring generation by generation leaves out no vertex of an infinite forest. These facts identify the first empty time with the total progeny in both the finite and infinite cases.
- Appending fresh variables after exhaustion cannot change the first zero. Use the step counts $0$ and $1$ directly for the two deterministic examples.

## Sources

- J. Pitman, [*Combinatorial Stochastic Processes*](https://www.cmat.edu.uy/~mordecki/digital-library/Pitman.Volume%201875_2006%20Ecole%20Saint-Flour%20XXXII%20-%202002%20Pitman/08_random_walks_and_random_forests_121-141.pdf), LNM 1875 (2006), §6.2, (6.15) and Lemma 6.3 (first passage to $-k$ for the walk started at zero and the queue interpretation of the forest coding).
- R. van der Hofstad, [*Random Graphs and Complex Networks*, Vol. I](https://rhofstad.win.tue.nl/NotesRGCN.pdf), §3.3, pp. 90–92, (3.3.1)–(3.3.2), Figure 3.4 and Lemma 3.6 (active-vertex walk and exhaustion with one ancestor); §3.5, pp. 97–98, (3.5.2) and the paragraph after Theorem 3.14 (the first-zero law for the walk started at $k$). Here the queue identifies the first zero pathwise for the realized forest, not just in distribution.
