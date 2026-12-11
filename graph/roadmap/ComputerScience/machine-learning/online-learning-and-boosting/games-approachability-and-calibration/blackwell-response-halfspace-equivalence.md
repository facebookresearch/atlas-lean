# Blackwell's characterization: response condition iff every containing halfspace is forceable

Let $I, J$ be finite nonempty sets, $E$ a real inner product space, $m : I \times J \to E$ a vector payoff and $S \subseteq E$ a nonempty complete convex set. Write $m(p,q) = \sum_{i,j} p(i)q(j)\,m(i,j)$. The following are equivalent.

1. (Response condition.) For every $q \in \Delta(J)$ there is $p \in \Delta(I)$ with $m(p,q) \in S$.
2. (Halfspace condition.) For every closed halfspace $\{x : \langle w, x\rangle \le c\} \supseteq S$ there is $p \in \Delta(I)$ with $\langle w, \sum_i p(i)\,m(i,j)\rangle \le c$ for every $j \in J$.

No finite-dimensionality of $E$ is assumed.

## Sources

- David Blackwell, "An analog of the minimax theorem for vector payoffs", Pacific Journal of Mathematics, 1956; it states the equivalence for closed convex sets in Euclidean $N$-space (§3, Theorem 3 and Corollary 2), and the extension to an arbitrary real inner product space $E$ (complete convex $S$, no finite-dimensionality) is proved here by the linked declaration.
