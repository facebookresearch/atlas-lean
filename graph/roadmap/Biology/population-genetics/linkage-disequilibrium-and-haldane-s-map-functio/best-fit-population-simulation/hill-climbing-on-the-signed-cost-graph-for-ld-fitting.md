# Hill climbing on the signed cost graph for LD fitting

Let an $n \times k$ binary haplotype matrix have assigned marker columns $j_1, \dots, j_k$ and a new column $j_{k+1}$. For a pattern $Z \in \{0, 1\}^k$ of the assigned columns, let $f(Z)$ and $t(Z)$ count the rows with pattern $Z$ and a $0$, respectively a $1$, in the new column. Let $c(0, 1) = -1$, $c(1, 0) = +1$ and $c(0, 0) = c(1, 1) = 0$. For integer targets $G_1, \dots, G_k$, the signed cost graph has the $2^k$ patterns as vertices and an edge $Z_1 \to Z_2$ when every $c(Z_1[l], Z_2[l])$ is $0$ or has the sign of $G_l$ (so it is $0$ when $G_l = 0$) and some $c(Z_1[l], Z_2[l])$ is not $0$. For patterns $Z_1, Z_2$ and $x \ge 0$, the move $\mathrm{Move}(Z_1 \to Z_2, x)$ changes the new column by putting a $1$ in place of the $0$ of $x$ rows with pattern $Z_1$, and a $0$ in place of the $1$ of $x$ rows with pattern $Z_2$, leaving the other rows unchanged. Let $p_l$ and $p_{k+1}$ be the proportions of $1$s in the columns $j_l$ and $j_{k+1}$, $Q_{10}$ the number of rows with a $1$ in column $j_l$ and a $0$ in the new column, and $D^{\mathrm{obs}}_l$ the [gametic linkage disequilibrium](../../../quantitative-genetics/dominance-linkage-disequilibrium/ld-d.md) of columns $j_l$ and $j_{k+1}$ for a row drawn uniformly at random.

**Theorem.**

1. The signed cost graph has no directed cycle.
2. Every move leaves $f(Z) + t(Z)$ unchanged for each pattern $Z$, and leaves $\sum_Z t(Z)$ unchanged.
3. After any finite sequence of moves, $\sum_Z t(Z)$ is the number $n_1$ of $1$s in the new column before the moves, and the proportion of $1$s in the new column, its minor allele frequency, is the same as before the moves.
4. If $n \ge 1$, then $D^{\mathrm{obs}}_l = \frac{1}{n}\bigl(n p_l (1 - p_{k+1}) - Q_{10}\bigr)$, and every move $\mathrm{Move}(Z_1 \to Z_2, x)$ adds $x\,c(Z_1[l], Z_2[l])$ to $n D^{\mathrm{obs}}_l$, for every assigned column $j_l$.

## Sources

- L. Parida and N. Haiminen, *SimBA: simulation algorithm to fit extant-population distributions*, BMC Bioinformatics 16 (2015), 82, Problem $k$-CMP, Eqs. (5)–(9), Lemmas 1–3 and Corollary 1. <https://doi.org/10.1186/s12859-015-0525-0> (PMCID: PMC4372275)
