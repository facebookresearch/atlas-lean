# Kron reduction of the complex-graph Laplacian

**Setting.** A chemical reaction network with $c$ complexes, $m$ species, complex stoichiometric matrix $Z \in \mathbb N^{m\times c}$ and complex-graph incidence matrix $B$ can be written, under enzyme kinetics in which each reaction rate has the form $v_j(x) = d_j(x)k_j\exp(Z_{S_j}^\top\mathrm{Ln}\,x)$ ($d_j$ rational, $d_j \equiv 1$ for mass action, $Z_{S_j}$ the substrate complex), as

$$\dot x = -Z\,L(x)\,\mathrm{Exp}\big(Z^\top\mathrm{Ln}\,x\big),$$

with a weighted Laplacian $L(x) \in \mathbb R^{c\times c}$ of the complex graph: nonnegative diagonal (zero exactly at complexes with no outgoing reaction), nonpositive off-diagonal entries and zero column sums, $\mathbb 1_c^\top L(x) = 0$.

**Proposition (Schur complement).** Let $\mathcal V_r$ be a set of complexes, partition $L(x)$ into blocks with $L_{22}(x)$ indexed by $\mathcal V_r$, and suppose that $L_{22}(x)$ is invertible. Set

$$\hat L(x) = L_{11}(x) - L_{12}(x)L_{22}(x)^{-1}L_{21}(x).$$

Then $\hat L(x)$ is again a weighted Laplacian on the remaining $\hat c = c - |\mathcal V_r|$ complexes: its diagonal entries are nonnegative, its off-diagonal entries have the Laplacian sign, and $\mathbb 1_{\hat c}^\top\hat L(x) = 0$ for every $x \in \mathbb R^m_+$.

**Reduction method.** Replacing $L(x)$ by $\hat L(x)$ and $Z$ by its columns for retained complexes yields a reduced network $\dot x = -\hat Z\hat L(x)\mathrm{Exp}(\hat Z^\top\mathrm{Ln}\,x)$ of the same form (a **Kron reduction**, as for resistive electrical networks), which keeps the form of a reaction network governed by enzyme kinetics on fewer complexes and approximates the transient behaviour of the retained metabolites.

## Proof sketch

Zero column sums pass to the Schur complement because $\mathbb 1^\top L = 0$ gives $\mathbb 1^\top L_{11} = -\mathbb 1^\top L_{21}$ and $\mathbb 1^\top L_{12} = -\mathbb 1^\top L_{22}$, so $\mathbb 1^\top\hat L = -\mathbb 1^\top L_{21} + \mathbb 1^\top L_{22}L_{22}^{-1}L_{21} = 0$; the sign pattern follows because $L_{22}^{-1}$ is entrywise nonnegative for an invertible M-matrix. Eliminating complexes reroutes the flows through them as direct reactions between their neighbours in the complex graph, exactly as Kron reduction replaces internal nodes of a resistor network by equivalent resistances between boundary nodes. In a yeast glycolysis model the reduction reproduces the transients of key metabolites with fewer equations.

## Remarks

**The source's version.** Proposition 4.1 of the source (Section IV.A, pp. 3–4 of the arXiv preprint) reads:

> Consider a chemical reaction network with weighted Laplacian matrix $L(x) \in \mathbb{R}^{c \times c}$ corresponding to the concentration vector $x$. Let $\mathcal{V}$ denote the set of vertices of the complex graph associated with the network. Then for any subset of vertices $\mathcal{V}_r \subset \mathcal{V}$, the Schur complement $\hat{L}(x)$ of $L(x)$ with respect to the indices corresponding to $\mathcal{V}_r$ satisfies the following properties:

with properties 1) and 2):

> All diagonal elements of $\hat{L}(x)$ are positive and off-diagonal elements are nonnegative for $x \in \mathbb{R}_+^m$.

This claim does not hold as printed: the Schur complement needs $L_{22}(x)$ to be invertible, its off-diagonal entries are nonpositive, and its diagonal entry at a retained complex with no outgoing reaction is zero; see the description for counterexamples.

> $1_{\hat{c}}^T \hat{L}(x) = 0$, where $\hat{c} := c - \dim(\mathcal{V}_r)$.

## Sources

- Shodhan Rao, Arjan van der Schaft, Karen van Eunen, Barbara M. Bakker and Bayu Jayawardhana, "Model-order reduction of biochemical reaction networks", in *2013 European Control Conference (ECC)*, IEEE, 2013, 4502–4507, <https://doi.org/10.23919/ecc.2013.6669587>. Preprint version: arXiv:1212.2438 (2012), Section 3 (dynamics under enzyme kinetics) and Proposition 4.1 (Section 4), <https://doi.org/10.48550/arXiv.1212.2438>.
