# Schmitz–MacLean embedded-network transformation

This page compares the Schmitz and MacLean reaction-network models of Wnt signaling through their embedded networks on the species they share. It asks whether a network transformation carries the embedded Schmitz network onto an augmented MacLean embedded network, and how many reactions and kinetics it leaves unchanged.

**Setting.** A chemical reaction network $\mathscr{N}$ has a species set $\mathscr{S}$, a set of complexes (non-negative integer combinations of species) and a set of reactions $y \to y'$ between complexes. A reaction $0 \to X$ is an inflow (constant supply) of a species $X$, and $X \to 0$ is an outflow (degradation) of $X$. The *stoichiometric subspace* of $\mathscr{N}$ is the span of its reaction vectors $y' - y$. A subset of the reactions defines a *subnetwork*, and $\mathscr{N} \setminus R$ is the subnetwork obtained by removing the reactions in $R$. For a subset $\mathscr{S}' \subseteq \mathscr{S}$, the *embedded network* $\mathscr{N}|_{\mathscr{S}'}$ is obtained by deleting all species outside $\mathscr{S}'$ from every complex and then discarding trivial reactions (those whose reactant and product become equal) and duplicates.

A *kinetics* $K$ assigns to each reaction $y \to y'$ a rate function $K_{y \to y'}$ of the vector $x$ of species concentrations. It is *mass action* if $K_{y \to y'}(x) = k_{y \to y'} \prod_i x_i^{y_i}$ for some $k_{y \to y'} > 0$. It is *generalized mass action* if $K_{y \to y'}(x) = k_{y \to y'} \prod_i x_i^{\alpha_i}$ with positive real exponents $\alpha_i$ that need not equal the coefficients $y_i$. A reaction of such a system is mass action when its exponents are the $y_i$. The *species-formation rate function* of $(\mathscr{N}, K)$ is $f(x) = \sum_{y \to y'} K_{y \to y'}(x)\,(y' - y)$.

Two kinetic systems $(\mathscr{N}, K)$ and $(\mathscr{N}^*, K^*)$ are *dynamically equivalent* if they have the same species set and the same domain and define the same species-formation rate function. Such an equivalence, with stoichiometric subspaces $S$ and $S^*$, is a *network transformation* if $S \subseteq S^*$, $S \supseteq S^*$ or $S = S^*$. A system *transforms into* another when there is a network transformation from the first to the second. The transformation is the *identity* on a reaction when that reaction and its kinetics stay unchanged in the target.

**Wnt models.** The Schmitz network $\mathscr{N}_S$ is the reaction network of the Wnt signaling model of Schmitz, Rateitschak and Wolkenhauer (2013), with 11 species. The MacLean network $\mathscr{N}_M$ is the reaction network of the Wnt model of MacLean, Rosen, Byrne and Harrington (2015). Their common species are $A_1, \ldots, A_9$. Among them, $A_1$ is the active destruction complex, $A_4$ is β-catenin and $A_5$ is β-catenin in the nucleus. $\mathscr{N}_{SE}$ and $\mathscr{N}_{ME}$ are the embedded networks of $\mathscr{N}_S$ and $\mathscr{N}_M$ with respect to these common species. $\mathscr{N}_{SE}$ has 15 reactions, and the *mass-action embedded Schmitz network* is $\mathscr{N}_{SE}$ with mass-action kinetics.

**Theorem.** The mass-action embedded Schmitz network transforms into the subnetwork $\mathscr{N}_{MEA} \setminus \{A_4 \to 0,\ A_5 \to 0\}$ of the *augmented* MacLean embedded network $\mathscr{N}_{MEA} := \mathscr{N}_{ME} \cup \{A_1 \rightleftarrows 2A_1\}$ (the MacLean embedded network with the two reactions $A_1 \to 2A_1$, $2A_1 \to A_1$ added), a generalized mass-action system that is mass action in $14$ of $19$ reactions, and the transformation is the identity on $11$ of the $15$ Schmitz reactions.

## Depends on

- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)

## Proof depends on

None.

## Expansion

Embedding is the network analogue of projecting onto shared coordinates: it keeps exactly the reactions visible through the common species, so differences in auxiliary intermediates disappear. Counting fixed versus transformed reactions gives a quantitative notion of how close two published models are.

## Sources

- B. S. Hernandez, P. V. N. Lubenia and E. R. Mendoza, "Embedding-based comparison of reaction networks of Wnt signaling", *Match Communications in Mathematical and in Computer Chemistry* 93(1) (2024), 235–245, Theorem 5.2 (Section 5), <https://doi.org/10.46793/match.93-1.223h> (preprint arXiv:2404.06515).
