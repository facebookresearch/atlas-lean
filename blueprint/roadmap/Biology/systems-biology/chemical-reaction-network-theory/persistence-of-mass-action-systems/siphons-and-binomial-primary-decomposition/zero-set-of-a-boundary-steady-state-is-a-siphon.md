# Zero set of a boundary steady state is a siphon

This page is about steady states of a mass-action system that lie on the boundary of the nonnegative orthant. It asks what can be said about the set of species that are absent at such a steady state, for any reaction network.

Let $G$ be a chemical reaction network on species $c_1,\dots,c_s$ with complexes $c^{y_1},\dots,c^{y_n}$ (monomials) and mass-action dynamics $\dot c=\sum_{c^{y_i}\to c^{y_j}}\kappa_{ij}c^{y_i}(y_j-y_i)$ with rate constants $\kappa_{ij}>0$. Here $y_i=(y_{i1},\dots,y_{is})$ is the exponent vector of the $i$-th complex, $c^{y_i}=c_1^{y_{i1}}\cdots c_s^{y_{is}}$, the sum runs over the reactions $c^{y_i}\to c^{y_j}$ (the directed edges of $G$), and the complex $c^{y_i}$ contains $c_a$ when $y_{ia}>0$. Write $[s]=\{1,\dots,s\}$. A nonempty $Z\subseteq[s]$ is a **siphon** if for every $z\in Z$ and every reaction $c^{y_i}\to c^{y_j}$ whose product complex contains $c_z$, the reactant complex $c^{y_i}$ contains some $c_a$ with $a\in Z$. Being a siphon does not depend on the rate constants.

A **steady state** is a point $\gamma\in\mathbb R^s_{\ge0}$ (all coordinates $\gamma_i$ nonnegative) at which the right-hand side of the mass-action dynamics is zero. Let $\partial\mathbb R^s_{\ge0}$ be the boundary of the nonnegative orthant, that is, the points of $\mathbb R^s_{\ge0}$ with at least one zero coordinate. A **boundary steady state** is a steady state in $\partial\mathbb R^s_{\ge0}$.

**Lemma.** Fix the network $G$. If $\gamma\in\partial\mathbb R^s_{\ge0}$ is a boundary steady state, its zero set $Z=\{i:\gamma_i=0\}$ is a siphon.

## Proof sketch

At a boundary steady state, every reaction producing a zero species must have zero flux, so its reactant complex contains a zero species.

## Depends on

- [Is Siphon](siphon-prime-decomposition/is-siphon.md)

## Proof depends on

None.

## Sources

- Anne Shiu and Bernd Sturmfels, "Siphons in Chemical Reaction Networks", *Bulletin of Mathematical Biology* 72 (2010), 1448–1463, <https://doi.org/10.1007/s11538-010-9502-y>. Preprint version: arXiv:0904.4529 (2009), Lemma 2.2; published in Bulletin of Mathematical Biology 72 (2010), <https://doi.org/10.48550/arXiv.0904.4529>.
