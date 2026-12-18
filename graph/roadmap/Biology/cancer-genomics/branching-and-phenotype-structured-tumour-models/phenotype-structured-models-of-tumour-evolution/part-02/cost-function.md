# Cost functions

A cost function is a map $f : \mathbb{N} \times \mathbb{Z} \to
\mathbb{N} \cup \{\infty\}$: $f(c, \delta)$ is the cost of altering a copy number $c$ by the
amount $\delta$, and the value $\infty$ (written $\top$) forbids that alteration. The source takes
the values of $f$ positive (`IsPositive`); the definitions below do not assume it.

## Sources

- G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Minimum cost transformations", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889).
