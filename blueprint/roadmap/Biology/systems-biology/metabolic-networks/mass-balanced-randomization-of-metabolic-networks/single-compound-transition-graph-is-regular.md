# Single-compound transition graph is regular

This page concerns the graph of all networks that can be reached from a metabolic network by single-compound mass-equivalent substitutions. It asks whether every network in this graph offers the same number of substitutions.

**Setting.** A metabolic network is a directed bipartite graph $G = (V_c \cup V_r, E)$ of compounds $V_c$ and reactions $V_r$. A reaction $r$ has substrates $r_{\mathrm{in}}$, products $r_{\mathrm{out}}$ and stoichiometric coefficients $s_{c,r} \in \mathbb N_{>0}$. Each compound has a mass vector $m_c \in \mathbb N^n$ of element counts (e.g. over C, H, N, O, P, S). A reaction is **mass balanced** iff

$$\sum_{c \in r_{\mathrm{in}}} s_{c,r} m_c = \sum_{c \in r_{\mathrm{out}}} s_{c,r} m_c.$$

Two compounds are **mass equivalent** iff their (non-zero) mass vectors are linearly dependent. This is an equivalence relation with classes $\sigma(c)$. In reaction $r$, a substrate (product) $c$ is *substitutable* by $c'$, written $c \sim_r c'$, iff $c' \in \sigma(c)$ and $c'$ is not already a substrate (product) of $r$. A substitution replaces $c$ by $c'$ and rescales the coefficients, so $r$ stays mass balanced. Let $\Psi_s(r)$ be the set of such substitutions $(c, c')$ in $r$. The **transition graph** $\Sigma_G$ has as nodes the networks reachable from a given network $G_0$ by substitutions, and an edge for each substitution. It is undirected (substitutions are reversible) and connected. The degree $d(G)$ of a network $G$ in $\Sigma_G$ is its number of available substitutions. $\Sigma_G$ is regular iff all its nodes have the same degree.

**Theorem.** If only individual compounds are substituted, every network $G \in \Sigma_G$ has the same number of available substitutions, $d(G) = \sum_{r \in V_r}|\Psi_s(r)| = d(G_0)$, i.e. $\Sigma_G$ is regular.

## Expansion

Suppose $x$ in reaction $r$ is replaced by $y \in \sigma(x)$, giving $r'$. The available substitutions for $y$ in $r'$ are those for $x$ in $r$, with $x \sim_r y$ traded for $y \sim_{r'} x$, by symmetry of mass equivalence. For any other participant $z$, transitivity gives $z \in \sigma(x) \iff z \in \sigma(y)$, so $z$'s options also merely trade $y$ for $x$. Hence $|\Psi_s(r')| = |\Psi_s(r)|$ and all other reactions are untouched, so the degree of the network in $\Sigma_G$ is unchanged.

## Sources

- G. Basler, O. Ebenhöh, J. Selbig, Z. Nikoloski, "Mass-balanced randomization of metabolic networks", Bioinformatics 27(10) (2011) 1397–1403, Theorem 1 (Section 3.2), <https://doi.org/10.1093/bioinformatics/btr145>, PMCID PMC3087954.
