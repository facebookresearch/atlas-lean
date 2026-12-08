# Substitution walk has uniform stationary law

This page concerns the random walk that mass-balanced randomization performs on the transition graph of single-compound substitutions. It asks what the long-run distribution of this walk over networks is.

**Setting.** A metabolic network is a directed bipartite graph $G = (V_c \cup V_r, E)$ of compounds $V_c$ and reactions $V_r$. A reaction $r$ has substrates $r_{\mathrm{in}}$, products $r_{\mathrm{out}}$ and stoichiometric coefficients $s_{c,r} \in \mathbb N_{>0}$. Each compound has a mass vector $m_c \in \mathbb N^n$ of element counts. Two compounds are **mass equivalent** iff their (non-zero) mass vectors are linearly dependent, with classes $\sigma(c)$. In reaction $r$, a substrate (product) $c$ is *substitutable* by $c'$ iff $c' \in \sigma(c)$ and $c'$ is not already a substrate (product) of $r$. A substitution replaces $c$ by $c'$ and rescales the coefficients. The **transition graph** $\Sigma_G$ has as nodes the networks reachable from a given network $G_0$ by substitutions, and an edge for each substitution. It is undirected (substitutions are reversible) and connected. The degree $d(G)$ of a network $G$ in $\Sigma_G$ is its number of available substitutions. When only individual compounds are substituted, $\Sigma_G$ is regular, by [Single-compound transition graph is regular](single-compound-transition-graph-is-regular.md). A stationary distribution of the walk is a probability distribution on the nodes of $\Sigma_G$ that one step of the walk leaves unchanged. $\Sigma_G$ is bipartite iff its nodes split into two sets such that every edge joins the two sets.

**Theorem.** If only individual compounds are substituted, then the random walk that picks one of the $d(G)$ available substitutions uniformly at random has the uniform distribution on $\Sigma_G$ as its stationary distribution, and converges to it when $\Sigma_G$ is non-bipartite.

## Expansion

This is the standard fact that a simple random walk on a connected regular graph has uniform stationary distribution, convergent for non-bipartite graphs. The single-compound sample space is astronomically large (about $10^{957}$ networks for one genome-scale *E. coli* model), which is why uniformity of the sampler matters.

## Sources

- G. Basler, O. Ebenhöh, J. Selbig, Z. Nikoloski, "Mass-balanced randomization of metabolic networks", Bioinformatics 27(10) (2011) 1397–1403, Section 3.2 (the classical random-walk theorem applied with Theorem 1), <https://doi.org/10.1093/bioinformatics/btr145>, PMCID PMC3087954.
