# Kron reduction of the complex-graph Laplacian

**Setting.** A chemical reaction network has $m$ species and $c$ complexes. For each species concentration vector $x \in \mathbb R^m_+$, let $L(x) \in \mathbb R^{c\times c}$ be the weighted Laplacian of its complex graph, in column form: its diagonal entries are nonnegative, its off-diagonal entries are nonpositive and its columns sum to zero, $\mathbb 1_c^\top L(x) = 0$. Write $a \to b$ when $L(x)_{ba} < 0$, that is, when a reaction leads from complex $a$ to complex $b$.

**Proposition (Schur complement).** Let $\mathcal V_r$ be a set of complexes such that, for every $x \in \mathbb R^m_+$, from every complex in $\mathcal V_r$ there is a directed path of such edges to a complex outside $\mathcal V_r$. Partition $L(x)$ into blocks with $L_{22}(x)$ indexed by $\mathcal V_r$. Then, for every $x \in \mathbb R^m_+$, $L_{22}(x)$ is invertible and

$$\hat L(x) = L_{11}(x) - L_{12}(x)L_{22}(x)^{-1}L_{21}(x)$$

is again a weighted Laplacian on the remaining $\hat c = c - |\mathcal V_r|$ complexes: its diagonal entries are nonnegative, its off-diagonal entries are nonpositive, and $\mathbb 1_{\hat c}^\top\hat L(x) = 0$.

## Remarks

**The source's claims beyond the statement above.** Its abstract (p. 1) reads:

> In this paper we propose a model-order reduction method for chemical reaction networks governed by general enzyme kinetics, including the mass-action and Michaelis-Menten kinetics. The model-order reduction method is based on the Kron reduction of the weighted Laplacian matrix which describes the graph structure of complexes in the chemical reaction network. We apply our method to a yeast glycolysis model, where the simulation result shows that the transient behaviour of a number of key metabolites of the reduced-order model is in good agreement with those of the full-order model.

On the dynamics (Section III, p. 3):

> It can also be verified that the vector $Bv(x)$ for the mass action reaction rate vector $v(x)$ is equal to $-L(x)\text{Exp}(Z^T \text{Ln}(x))$, where the mapping $\text{Exp}: \mathbb{R}^c \to \mathbb{R}_+^c$ has been defined at the end of the Introduction. Hence the dynamics can be compactly written as
>
> $$\dot{x} = -ZL(x)\text{Exp}(Z^T \text{Ln}(x))$$

Its Proposition 4.1 (Section IV.A, pp. 3–4) reads:

> Consider a chemical reaction network with weighted Laplacian matrix $L(x) \in \mathbb{R}^{c \times c}$ corresponding to the concentration vector $x$. Let $\mathcal{V}$ denote the set of vertices of the complex graph associated with the network. Then for any subset of vertices $\mathcal{V}_r \subset \mathcal{V}$, the Schur complement $\hat{L}(x)$ of $L(x)$ with respect to the indices corresponding to $\mathcal{V}_r$ satisfies the following properties:

with properties 1) and 2):

> All diagonal elements of $\hat{L}(x)$ are positive and off-diagonal elements are nonnegative for $x \in \mathbb{R}_+^m$.

This claim does not hold as printed: the Schur complement needs $L_{22}(x)$ to be invertible, its off-diagonal entries are nonpositive, and its diagonal entry at a retained complex with no outgoing reaction is zero; see the description for counterexamples.

> $1_{\hat{c}}^T \hat{L}(x) = 0$, where $\hat{c} := c - \dim(\mathcal{V}_r)$.

On the reduced network (Section IV.A, p. 4):

> Reduction will be performed by deleting certain complexes in the complex graph, resulting in a reduced complex graph with weighted Laplacian $\hat{L}(x)$. Furthermore, leaving out the corresponding columns of the complex stoichiometric matrix $Z$ one obtains a reduced complex stoichiometric matrix $\hat{Z}$ (with as many columns as the remaining number $(\hat{c})$ of complexes in the complex graph). […] Note that $\hat{\Sigma}$ is again a chemical reaction network governed by enzyme kinetics, with a reduced number of complexes and with, in general, a different set of boundary fluxes and reactions (edges of the complex graph).

## Sources

- Shodhan Rao, Arjan van der Schaft, Karen van Eunen, Barbara M. Bakker and Bayu Jayawardhana, "Model-order reduction of biochemical reaction networks", in *2013 European Control Conference (ECC)*, IEEE, 2013, 4502–4507, <https://doi.org/10.23919/ecc.2013.6669587>. Preprint version: arXiv:1212.2438 (2012), Section 3 (dynamics under enzyme kinetics) and Proposition 4.1 (Section 4), <https://doi.org/10.48550/arXiv.1212.2438>.
