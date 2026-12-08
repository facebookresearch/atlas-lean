# The greedy algorithm finds maximum-weight independent sets for real weights

Let $M$ be a matroid on a finite ground set $E$ and let $c : E \to \mathbb{R}$ be a weight function, possibly with negative values. Number the elements as $e_1, \dots, e_m$ so that $c(e_1) \ge c(e_2) \ge \dots \ge c(e_m)$, start from $S_0 = \emptyset$ and $k = 0$, and for $j = 1, \dots, m$ add $e_j$ when $S_k \cup \{e_j\}$ is independent, setting $S_{k+1} = S_k \cup \{e_j\}$ and increasing $k$ by one. Then for every $k$ reached, $S_k$ has the largest total weight $c(S_k) = \sum_{e \in S_k} c(e)$ among all independent sets of size $k$. Consequently, if the scan stops after the last index $q$ with $c(e_q) \ge 0$, the set it returns has the largest total weight among all independent sets of $M$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Michel X. Goemans, "Lecture notes on matroid optimization", MIT 18.433 Combinatorial Optimization, Handout 9 (March 20, 2009), Section 4.2, Theorem 4.2, its proof and the paragraph after it (pp. 5–6).
