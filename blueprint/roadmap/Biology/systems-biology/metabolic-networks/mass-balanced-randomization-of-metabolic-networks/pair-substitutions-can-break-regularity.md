# Pair substitutions can break regularity

This page concerns the transition graph of mass-balanced randomization when pairs of substrates or products may also be replaced together. It asks whether all networks in this graph still offer the same number of substitutions.

**Setting.** A metabolic network is a directed bipartite graph $G = (V_c \cup V_r, E)$ of compounds $V_c$ and reactions $V_r$. A reaction $r$ has substrates $r_{\mathrm{in}}$, products $r_{\mathrm{out}}$ and stoichiometric coefficients $s_{c,r} \in \mathbb N_{>0}$. Each compound has a mass vector $m_c \in \mathbb N^n$ of element counts. A reaction is **mass balanced** iff

$$\sum_{c \in r_{\mathrm{in}}} s_{c,r} m_c = \sum_{c \in r_{\mathrm{out}}} s_{c,r} m_c.$$

Two compounds are **mass equivalent** iff their (non-zero) mass vectors are linearly dependent, with classes $\sigma(c)$. Two pairs of compounds $(c,k)$ and $(c',k')$ are mass equivalent iff $m_c + m_k$ and $m_{c'} + m_{k'}$ are linearly dependent, with classes $\sigma(c,k)$. In reaction $r$, a substrate (product) $c$ is *substitutable* by $c'$ iff $c' \in \sigma(c)$ and $c'$ is not already a substrate (product) of $r$. Let $\Psi_s(r)$ be the set of such substitutions. A pair of distinct substrates (products) $(c,k)$ is substitutable by a pair of distinct compounds $(c',k')$ iff $(c',k') \in \sigma(c,k)$, neither $c'$ nor $k'$ is already a substrate (product) of $r$, and there are coefficients in $\mathbb N_{>0}$ for the new reaction that make it mass balanced. Let $\Psi_p(r)$ be the set of such pair substitutions. The **transition graph** $\Sigma_G$ has as nodes the networks reachable from a given network $G_0$ by substitutions from $\Psi_s(r) \cup \Psi_p(r)$, and an edge for each substitution. The degree $d(G)$ of a network $G$ in $\Sigma_G$ is its number of available substitutions. $\Sigma_G$ is regular iff all its nodes have the same degree.

**Proposition.** When pairs of compounds may also be substituted (requiring a solvable mass-balance system for the new coefficients), $\Sigma_G$ need not be regular.

## Sources

- G. Basler, O. Ebenhöh, J. Selbig, Z. Nikoloski, "Mass-balanced randomization of metabolic networks", Bioinformatics 27(10) (2011) 1397–1403, Section 3.2, <https://doi.org/10.1093/bioinformatics/btr145>, PMCID PMC3087954.
