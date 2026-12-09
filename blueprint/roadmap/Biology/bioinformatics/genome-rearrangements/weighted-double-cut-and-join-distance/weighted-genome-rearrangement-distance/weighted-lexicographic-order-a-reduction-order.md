# Weighted lexicographic order: a reduction order

This page concerns words over a finite set of weighted rearrangements, ordered first by total weight and then lexicographically. It asks whether this order has the properties needed to prove that rewriting systems on such words terminate.

**Setting.** Let $S$ be a non-empty finite set, for example a set of allowed rearrangements, with positive weights $\omega : S \to \mathbb{R}_{>0}$. A word over $S$ is a finite sequence $s_1s_2\cdots s_k$ of elements of $S$, and $S^*$ is the set of all words over $S$, including the empty word.

**Weighted lexicographic order.** Fix a total order $\succ$ on $S$. For words $u = s_1\cdots s_k$ and $v = t_1\cdots t_l$, let $u > v$ if $\sum\omega(s_i) > \sum\omega(t_i)$, or if the weights are equal and $s_p \succ t_p$ at the first position $p$ where they differ.

**Reduction orders and termination.** A reduction order on $S^*$ is a transitive relation $>$ on $S^*$ with three properties. It is total: for all $s, t \in S^*$, exactly one of $s > t$, $t > s$ and $s = t$ holds. It is compatible with concatenation: $s > t$ implies $asb > atb$ for all $a, b \in S^*$. It is well-founded: there is no infinite sequence $s_0 > s_1 > s_2 > \cdots$. A rewriting system is a set of rules $l \to r$ with $l, r \in S^*$. Under a rule $l \to r$, a word $ulv$ rewrites to $urv$ for all $u, v \in S^*$. The system terminates if there is no infinite sequence of words $w_0 \to w_1 \to w_2 \to \cdots$ in which each word rewrites to the next.

**Proposition.** For finite $S$, the weighted lexicographic order is a reduction order on $S^*$: it is total, compatible with concatenation ($s > t \Rightarrow asb > atb$), and well-founded. Hence any rewriting system whose rules $l \to r$ satisfy $l > r$ terminates.

## Expansion

Termination: every element of $S$ weighs at least $\min_S\omega > 0$, so only finitely many words have weight below any given bound, and no infinite strictly decreasing chain exists.

## Sources

- S. Bhatia, A. Egri-Nagy, S. Serdoz, C. E. Praeger, V. Gebhardt and A. Francis, "A path-deformation framework for determining weighted genome rearrangement distance", arXiv:2008.05560 (2020), Proposition 5.4, <https://doi.org/10.48550/arXiv.2008.05560>.
