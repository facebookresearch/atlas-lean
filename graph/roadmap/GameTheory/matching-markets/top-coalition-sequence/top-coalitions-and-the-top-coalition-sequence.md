# Top coalitions and the top coalition sequence

In [one-to-many matching with coalitional stability](one-to-many-matching-with-coalitional-stability.md), let $F' \subseteq F$ and $W' \subseteq W$. A firm $\hat f \in F'$ and a set $\hat W \subseteq W'$ with $|\hat W| \le q_{\hat f}$ form a *top coalition in $F' \cup W'$* if (i) $\tilde u_{\hat f}(\hat W) \ge \tilde u_{\hat f}(W'')$ for every $W'' \subseteq W'$ with $|W''| \le q_{\hat f}$, and (ii) $\hat f \succeq_w f'$ for every $w \in \hat W$ and every $f' \in F' \cup \{w\}$: they are each other's favourites among the remaining players.

The *top coalition sequence* is produced by the following procedure. Start with the empty sequence. While the players not yet in the sequence contain a top coalition $(\hat f, \hat W)$, append one such pair and remove $\hat f$ and $\hat W$ from the remaining players; stop when the remaining players contain no top coalition.

## Depends on

- [One-to-many matching with coalitional stability](one-to-many-matching-with-coalitional-stability.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Ce Liu, "Stability in repeated matching markets", Theoretical Economics 18 (2023), 1711–1757, Section 2.2 (Definition 2). <https://doi.org/10.3982/TE4898>
