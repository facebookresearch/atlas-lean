# Azuma bound for almost-uniform pair sampling

This page concerns the random walk of mass-balanced randomization when both single compounds and pairs of compounds may be substituted. It asks how likely it is that this walk samples networks almost uniformly.

**Setting.** A metabolic network is a directed bipartite graph $G = (V_c \cup V_r, E)$ of compounds $V_c$ and reactions $V_r$. A reaction $r$ has substrates $r_{\mathrm{in}}$, products $r_{\mathrm{out}}$ and stoichiometric coefficients $s_{c,r} \in \mathbb N_{>0}$. Each compound has a mass vector $m_c \in \mathbb N^n$ of element counts. A reaction is **mass balanced** iff

$$\sum_{c \in r_{\mathrm{in}}} s_{c,r} m_c = \sum_{c \in r_{\mathrm{out}}} s_{c,r} m_c.$$

Two compounds (two pairs of compounds) are **mass equivalent** iff their mass vectors (the sums of their mass vectors) are linearly dependent. A substrate (product) $c$, or a pair of substrates (products), of $r$ may be replaced by a mass-equivalent compound or pair that is not already a substrate (product) of $r$. For pairs, this also needs positive integer coefficients that keep $r$ mass balanced. The **transition graph** $\Sigma_G$ has as nodes the networks reachable from a given network $G_0$ by such substitutions, and an edge for each substitution. The degree $d(G)$ of a network $G$ in $\Sigma_G$ is its number of available substitutions, and $\bar d$ is the average degree of $\Sigma_G$. The walk $G_0, G_1, \dots, G_t$ picks an available substitution uniformly at random at each step. Let $Y_i = |d(G_i) - d(G_{i+1})|$ be the degree difference between neighbours on the walk. The power-law model assumes that the $Y_i$ are independent and identically distributed with $P(Y = k) = C k^{-\gamma}$, for a positive constant $C$ and an exponent $\gamma$. Let $\delta = E[Y]$ be the expected degree difference. Sampling is almost uniform when $\Sigma_G$ is almost regular, that is, when the degrees of any two of its nodes stay close to each other relative to $\bar d$. The generalized Azuma inequality (Chung and Lu) bounds the probability that the martingale $X_j = \sum_{k<j} Y_k + \sum_{k \ge j} E[Y_k]$, $0 \le j \le t$, deviates from $X_0$ by at least $\lambda$ after $t$ steps.

**Theorem.** When pairs of compounds may also be substituted, under an empirically supported power-law model of degree differences along the walk, a generalized Azuma inequality bounds the probability that sampling deviates from almost-uniform.

## Sources

- G. Basler, O. Ebenhöh, J. Selbig, Z. Nikoloski, "Mass-balanced randomization of metabolic networks", Bioinformatics 27(10) (2011) 1397–1403, Theorem 2 and Corollary (Section 3.2), <https://doi.org/10.1093/bioinformatics/btr145>, PMCID PMC3087954.
