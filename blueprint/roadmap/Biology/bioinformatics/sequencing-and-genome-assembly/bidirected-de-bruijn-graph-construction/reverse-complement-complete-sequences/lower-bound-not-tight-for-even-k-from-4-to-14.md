# Lower bound not tight for even k from 4 to 14

For even $k$, does an optimal RC complete sequence reach the counting lower bound on length? This page answers that question for each even $k$ from $4$ to $14$.

Work over the DNA alphabet $\{A,C,G,T\}$ with complement $A \leftrightarrow T$, $C \leftrightarrow G$; $\mathrm{RC}(s)$ is $s$ reversed and complemented. Measure the length of a sequence by its number of $k$-mers (a sequence of length $t$ has $t + k - 1$ letters). A sequence $s$ is *RC complete of order $k$* if for every $k$-mer $x$ at least one of $x$, $\mathrm{RC}(x)$ occurs in $s$; it is *optimal* if no RC complete sequence of order $k$ is shorter. Let $L(k)$ be the optimal length. For even $k$ the *bound* is the lower bound $L(k) \ge (4^k + 4^{k/2})/2$ ([Length lower bound for RC complete sequences](length-lower-bound-for-rc-complete-sequences.md)), and it is *tight* if $L(k) = (4^k + 4^{k/2})/2$.

**Proposition.** Let $k$ be even with $4 \le k \le 14$. The bound is not tight: $L(k) > (4^k + 4^{k/2})/2$.

## Depends on

- [Length lower bound for RC complete sequences](length-lower-bound-for-rc-complete-sequences.md)

## Proof depends on

- [Length lower bound for RC complete sequences](length-lower-bound-for-rc-complete-sequences.md)
- [Optimal RC complete sequences for even k](optimal-rc-complete-sequences-for-even-k.md)

## Sources

- Y. Orenstein, R. Shamir, "Design of shortest double-stranded DNA sequences covering all k-mers with applications to protein-binding microarrays and synthetic enhancers", *Bioinformatics* (2013), Section 4, Table 1, <https://doi.org/10.1093/bioinformatics/btt230> (PMC3694677).
