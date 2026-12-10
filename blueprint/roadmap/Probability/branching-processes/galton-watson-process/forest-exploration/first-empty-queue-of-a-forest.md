# Total progeny is the first empty queue in forest exploration

Let $k\ge1$ and let $F$ be a finite plane forest of $k$ trees with $n$ vertices and tree sizes $n_1,\ldots,n_k$. Let $x_i$ be the number of children of the $i$th vertex of $F$ in depth-first order, or in breadth-first order of each tree taken tree by tree, and set $S_0=k$ and $S_j=k+\sum_{i=1}^j(x_i-1)$ for $1\le j\le n$. Then $S$ first reaches $0$ at time $n$, and for each $1\le i\le k$ it first reaches $k-i$ at the time $n_1+\cdots+n_i$ when the search of the $i$th tree is completed.

For a Galton–Watson forest with $k$ ancestors and offspring law $\nu$, the total number of vertices has the law of the first time the walk started at $k$ with independent steps $X_i-1$, $X_i\sim\nu$, reaches $0$.

## Depends on

- [Independent offspring in breadth-first forest exploration](offspring-law-under-forest-exploration.md)

## Expansion

- Identify a source for the pathwise first-zero identity when all roots enter the same queue. Cover both finite and infinite total progeny, and specify where the queue interpretation stops.
- Prove the pathwise version for the single first-in–first-out queue of all $k$ roots in [independent offspring in breadth-first forest exploration](offspring-law-under-forest-exploration.md), with its padded sequence $(X_i)$ (derived, not stated in the sources): the walk $S_n=k+\sum_{i\le n}(X_i-1)$ satisfies $\tau=\inf\{n\ge1:S_n=0\}$ pathwise, with $\inf\varnothing=\infty$, including when the forest is infinite, and for $n<\tau$, $S_n$ counts the discovered but not yet explored vertices. Check the examples $k=1$, $\nu=\delta_0$ (first zero at $1$) and $\nu=\delta_1$ (a walk constantly equal to $1$ and an infinite forest).

## Sources

- J. Pitman, [*Combinatorial Stochastic Processes*, Chapter 6, author's draft of March 2005](https://bibserver.berkeley.edu/csp/march05/006.pdf), §6.2, (15) and Lemma 3 (the depth-first or tree-by-tree breadth-first coding of a finite plane forest by a lattice walk first reaching $-k$, and the queue interpretation).
- R. van der Hofstad, [*Random Graphs and Complex Networks*, Vol. I](https://rhofstad.win.tue.nl/NotesRGCN.pdf), §3.3, pp. 90–92, (3.3.1)–(3.3.2), Figure 3.4 and Lemma 3.6 (active-vertex walk and exhaustion with one ancestor); §3.5, pp. 97–98, (3.5.2) and the paragraph after Theorem 3.14 (the first-zero law for the walk started at $k$).
