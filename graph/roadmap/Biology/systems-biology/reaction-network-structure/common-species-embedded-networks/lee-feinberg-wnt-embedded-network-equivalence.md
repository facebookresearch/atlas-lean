# Lee–Feinberg Wnt embedded-network equivalence

This page compares two reaction-network models of Wnt signaling, the Lee model and Feinberg's modification of it, through their embedded networks on the species they share. It asks how closely the two networks agree on that common core under mass-action kinetics.

**Setting.** A chemical reaction network $\mathscr{N}$ has a species set $\mathscr{S}$, a set of complexes (non-negative integer combinations of species) and a set of reactions $y \to y'$ between complexes. An *inflow reaction* $0 \to X$ is a constant supply of a species $X$. The *stoichiometric subspace* $S$ of $\mathscr{N}$ is the span of its reaction vectors $y' - y$. For a subset $\mathscr{S}' \subseteq \mathscr{S}$, the *embedded network* $\mathscr{N}|_{\mathscr{S}'}$ is obtained by deleting all species outside $\mathscr{S}'$ from every complex and then discarding trivial reactions (those whose reactant and product become equal) and duplicates.

A *kinetics* $K$ assigns to each reaction $y \to y'$ a rate function $K_{y \to y'}$ of the vector $x$ of species concentrations. It is *mass action* if $K_{y \to y'}(x) = k_{y \to y'} \prod_i x_i^{y_i}$ for some $k_{y \to y'} > 0$. The *species-formation rate function* of $(\mathscr{N}, K)$ is $f(x) = \sum_{y \to y'} K_{y \to y'}(x)\,(y' - y)$.

Two kinetic systems $(\mathscr{N}, K)$ and $(\mathscr{N}^*, K^*)$ are *dynamically equivalent* if they have the same species set and the same domain and define the same species-formation rate function, and *proximately equivalent* if there are kinetics $\widetilde K$, $\widetilde K^*$ differing from $K$, $K^*$ at most in their inflow reactions ($0 \to X$) such that $(\mathscr{N}, \widetilde K)$ and $(\mathscr{N}^*, \widetilde K^*)$ are dynamically equivalent. A dynamical equivalence from a system with stoichiometric subspace $S$ to one with stoichiometric subspace $S^*$ is *$S$-extending* if $S \subseteq S^*$. A *network operation* is such a transformation that changes a single reaction or a pair of reactions. For example, *splitting by reaction vector* replaces $y \to y'$ by two reactions $x \to x'$ and $z \to z'$ with the same kinetics and $y' - y = (x' - x) + (z' - z)$, and it is $S$-extending.

**Wnt models.** The Lee network $\mathscr{N}_L$ is the reaction network of the Wnt signaling model of Lee et al. (2003). The Feinberg network $\mathscr{N}_F$ is Feinberg's modification of it: the complex $A_{13} + A_{22} + A_{23}$ (active dishevelled, GSK3β and the axin–APC complex) is treated as a single species $A_{28}$, the reaction containing this complex is made reversible, and the species $A_{22}$ is eliminated. Each network has 15 species, and their 14 common species are $\mathscr{S}' = \{A_1, A_2, A_4, A_6, A_7, A_8, A_{10}, A_{12}, A_{13}, A_{23}, \ldots, A_{27}\}$. A network is *multi-stationary* if for some positive rate constants it admits more than one stoichiometrically compatible positive equilibrium, and *mono-stationary* otherwise.

**Theorem.** The embedded networks of the Lee (mono-stationary) and Feinberg (multi-stationary) Wnt models with respect to their common species are dynamically equivalent under mass action, except for one inflow reaction, via an $S$-extending network operation; hence they are proximately equivalent.

## Depends on

- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Projecting the 15-dimensional species space onto the common 14-dimensional subspace, the source reads this result as showing the strong dynamical similarity between the Lee and Feinberg systems (Section 4, after Theorem 4.1). The analysis challenges the absoluteness of the discrimination of the models into mono-stationary and multi-stationary, and it underscores the absence of a comparable relationship between the Feinberg and MacLean models (abstract; Section 6).

## Sources

- B. S. Hernandez, P. V. N. Lubenia and E. R. Mendoza, "Embedding-based comparison of reaction networks of Wnt signaling", *Match Communications in Mathematical and in Computer Chemistry* 93(1) (2024), 235–245, abstract, Section 3 (CSEN method and proximate equivalence), Theorem 4.1 and the text after it (Section 4), Section 6, <https://doi.org/10.46793/match.93-1.223h> (preprint arXiv:2404.06515).
