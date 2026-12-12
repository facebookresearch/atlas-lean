# AboveThreshold and the sparse vector technique

Fix a set $D$ of databases, a public threshold $T \in \mathbb{R}$, a cutoff $c \in \mathbb{N}$ and a horizon $n \in \mathbb{N}$, and an analyst who, after each finite history $h$ of answers, each $\top$ or $\bot$, either asks a query $q_h : D \to \mathbb{R}$ or stops; the analyst sees the answers, never the noise. Let $\rho_0, \rho_1, \dots$ (the *threshold noise*, one per phase) and $\nu_0, \nu_1, \dots$ (the *query noise*, one per query) be independent real random variables with arbitrary laws. On a database $x \in D$, the *sparse vector* mechanism answers at most $n$ queries: after a history $h$ of $i$ answers, $k$ of them $\top$, if $i < n$, $k < c$ and the analyst asks $q_h$, it answers $\top$ when $q_h(x) + \nu_i \ge T + \rho_k$ and $\bot$ otherwise; it stops when the analyst stops, after the $c$-th answer $\top$, or after $n$ answers. Its output on $x$ is the law of its list of answers, a probability distribution on finite lists. A phase ends at each answer $\top$, and the next one uses fresh threshold noise, so the mechanism restarts AboveThreshold on the rest of the stream. *AboveThreshold* is the case $c = 1$: it stops after its first answer $\top$.

## Remarks

The technique is applied to queries of sensitivity $\Delta$, with the noise laws chosen so that the privacy budget is divided among at most $c$ positive answers; the sensitivity and the budget enter the choice of the noise and the privacy analysis, not the mechanism.

## Sources

- Cynthia Dwork and Aaron Roth, "The Algorithmic Foundations of Differential Privacy", Foundations and Trends in Theoretical Computer Science, 2014, §3.6, Algorithm 1 (p. 57) and Algorithm 2 (pp. 60–61), in the page numbering of [the authors' copy](https://www.cis.upenn.edu/~aaroth/Papers/privacybook.pdf).
