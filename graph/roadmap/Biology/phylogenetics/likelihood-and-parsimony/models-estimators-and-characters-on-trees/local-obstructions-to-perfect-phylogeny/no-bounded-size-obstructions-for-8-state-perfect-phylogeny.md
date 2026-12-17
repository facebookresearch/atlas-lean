# No bounded-size obstructions for 8-state perfect phylogeny

**Characters and perfect phylogenies.** Let $X$ be a finite set of taxa. For a positive integer $r$, an *$r$-state character* on $X$ is a partition $\chi = S_1 | \dots | S_{r'}$ of $X$ with $r' \le r$ (empty parts are ignored). A *tree on $X$* is an unrooted tree whose leaves are bijectively labelled by $X$. $T$ *displays* $\chi$ if every vertex of $T$ can be assigned to a part of $\chi$ so that, for each part $S_i$, the vertices assigned to $S_i$ induce a connected subgraph of $T$, and a taxon is assigned to $S_i$ exactly when it lies in $S_i$. A set $C$ of characters is *compatible*, and $T$ is a *perfect phylogeny* for $C$, if $T$ displays every $\chi \in C$.

**Local obstruction bounds.** For natural numbers $r$ and $t$, $t$ is a *local obstruction bound* for $r$ if, for every finite $X$ and every set $C$ of $r$-state characters on $X$, $C$ is compatible iff every subset of at most $t$ characters of $C$ is compatible.

**Theorem.** For every integer $t$ there is a set $C$ of $8$-state characters such that $C$ is incompatible but every subset of at most $t$ characters of $C$ is compatible. Concretely, for every even $n \ge 4$ there is an $8$-state character set on $2n$ taxa with $2n - 4$ characters that has no perfect phylogeny, while removing any single character leaves a compatible set. No local obstruction bound exists for $r = 8$, nor for any $r \ge 8$.

## Sources

- L. van Iersel, M. Jones, S. Kelk, "A third strike against perfect phylogeny", arXiv:1804.07232 (2018): Introduction (known values $f(2) = 2$, $f(3) = 3$ and the lower bound), Mathematical Definitions (characters, display, compatibility, Conjecture 1), Definitions 2–5 and 18 (the counterexample trees and characters), Theorem 31. <https://doi.org/10.48550/arXiv.1804.07232> Published version: Systematic Biology 68 (2019) 814–827, <https://doi.org/10.1093/sysbio/syz009>.
