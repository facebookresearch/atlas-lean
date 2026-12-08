# Minimum decycling sets contain companion sets

This page asks whether every minimum decycling set of the de Bruijn graph must contain, for some $(k-1)$-mer, all the $k$-mers that end with it, and, for some $(k-1)$-mer, all the $k$-mers that start with it. These are the sets of $k$-mers on which F-moves and RF-moves act.

**De Bruijn graph and decycling sets.** Let $D_k$ be the de Bruijn graph of order $k$ over an alphabet $\Sigma$ of size $\sigma$: its nodes are the $\sigma^k$ $k$-mers, with an edge $x \to y$ when the length-$(k-1)$ suffix of $x$ equals the prefix of $y$. A set $M$ of $k$-mers is a **decycling set** (an unavoidable set, or universal hitting set for all lengths) if $D_k \setminus M$ is acyclic. A **minimum decycling set** (MDS) is a decycling set of smallest size.

**Companions.** For $f \in \Sigma^{k-1}$ the left companions are $\mathrm{lc}(f) = \{af : a \in \Sigma\}$ and the right companions are $\mathrm{rc}(f) = \{fa : a \in \Sigma\}$; every left companion of $f$ has an edge to every right companion of $f$.

**Proposition.** Every MDS $M$ contains $\mathrm{lc}(f)$ for some $f \in \Sigma^{k-1}$ and $\mathrm{rc}(f')$ for some $f' \in \Sigma^{k-1}$.

## Expansion

For existence, suppose no right-companion set lies in $M$. Every $k$-mer $m$ is a left companion of its suffix $f_m$, and its out-neighbours are exactly $\mathrm{rc}(f_m)$, so some out-neighbour lies outside $M$. A walk avoiding $M$ can therefore be continued forever, and by finiteness it closes a cycle, contradicting decycling; the same argument on reversed edges gives a left-companion set.

## Sources

- Guillaume Marçais, Dan DeBlasio and Carl Kingsford, "Sketching Methods with Small Window Guarantee Using Minimum Decycling Sets", Journal of Computational Biology 31(7) (2024), 597–615, <https://doi.org/10.1089/cmb.2024.0544>: Section 4.1, Proposition 1 (Existence of F-moves); open copy: <https://par.nsf.gov/servlets/purl/10572285>. Preprint version: arXiv:2311.03592v1 (2023), <https://doi.org/10.48550/arXiv.2311.03592>.
