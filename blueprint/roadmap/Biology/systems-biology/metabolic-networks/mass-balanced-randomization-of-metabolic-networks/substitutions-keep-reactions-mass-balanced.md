# Substitutions keep reactions mass balanced

This page asks which features of a metabolic network survive when a compound in a reaction is replaced by a mass-equivalent compound. This replacement is the basic move of mass-balanced randomization of metabolic networks.

**Setting.** A metabolic network is a directed bipartite graph $G = (V_c \cup V_r, E)$ of compounds $V_c$ and reactions $V_r$. A reaction $r$ has substrates $r_{\mathrm{in}} = \{c \in V_c : (c,r) \in E\}$, products $r_{\mathrm{out}} = \{c \in V_c : (r,c) \in E\}$ and stoichiometric coefficients $s_{c,r} \in \mathbb N_{>0}$. The in-degree of $r$ is $|r_{\mathrm{in}}|$ and its out-degree is $|r_{\mathrm{out}}|$. The degree of a compound is the number of edges of $E$ at that compound. Each compound has a mass vector $m_c \in \mathbb N^n$ of element counts (e.g. over C, H, N, O, P, S). A reaction is **mass balanced** iff

$$\sum_{c \in r_{\mathrm{in}}} s_{c,r} m_c = \sum_{c \in r_{\mathrm{out}}} s_{c,r} m_c.$$

Two compounds are **mass equivalent** iff their (non-zero) mass vectors are linearly dependent. This is an equivalence relation with classes $\sigma(c)$. In reaction $r$, a substrate (product) $c$ is *substitutable* by $c'$ iff $c' \in \sigma(c)$ and $c'$ is not already a substrate (product) of $r$. A substitution replaces $c$ by $c'$ in $r$ and rescales the coefficients of $r$ to positive integers.

**Lemma.** Substitutions preserve the number of reactions, the in- and out-degree of every reaction and mass balance of every reaction; only compound degrees and coefficients change.

## Expansion

Unlike degree-preserving edge switches, which ignore chemistry and can create infeasible reactions, these randomizations remain chemically meaningful null models.

## Sources

- G. Basler, O. Ebenhöh, J. Selbig, Z. Nikoloski, "Mass-balanced randomization of metabolic networks", Bioinformatics 27(10) (2011) 1397–1403, Section 3.1, <https://doi.org/10.1093/bioinformatics/btr145>, PMCID PMC3087954.
