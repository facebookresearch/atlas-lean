# Strongly connected: boundary steady iff siphon

This page is about chemical reaction networks in which every complex can reach every other complex by a sequence of reactions. It asks which nonnegative points with some zero coordinates are steady states of the mass-action system.

Let $G$ be a chemical reaction network on species $c_1,\dots,c_s$ with complexes $c^{y_1},\dots,c^{y_n}$ (monomials) and mass-action dynamics $\dot c=\sum_{c^{y_i}\to c^{y_j}}\kappa_{ij}c^{y_i}(y_j-y_i)$ with rate constants $\kappa_{ij}>0$. Here $y_i=(y_{i1},\dots,y_{is})$ is the exponent vector of the $i$-th complex, $c^{y_i}=c_1^{y_{i1}}\cdots c_s^{y_{is}}$, the sum runs over the reactions $c^{y_i}\to c^{y_j}$ (the directed edges of $G$), and the complex $c^{y_i}$ contains $c_a$ when $y_{ia}>0$. Write $[s]=\{1,\dots,s\}$. A nonempty $Z\subseteq[s]$ is a **siphon** if for every $z\in Z$ and every reaction $c^{y_i}\to c^{y_j}$ whose product complex contains $c_z$, the reactant complex $c^{y_i}$ contains some $c_a$ with $a\in Z$. Being a siphon does not depend on the rate constants.

$G$ is **strongly connected** if between any two complexes there is a sequence of reactions. Every species **occurs in some complex** if for each $a\in[s]$ there is an $i\in[n]$ with $y_{ia}>0$. A **steady state** is a point $\gamma\in\mathbb R^s_{\ge0}$ (all coordinates $\gamma_i$ nonnegative) at which the right-hand side of the mass-action dynamics is zero. A **boundary steady state** is a steady state with at least one zero coordinate. The **zero set** of $\gamma$ is $\{i\in[s]:\gamma_i=0\}$.

**Lemma.** Assume that every species occurs in some complex. If $G$ is strongly connected, then $\gamma\in\mathbb R^s_{\ge0}$ is a boundary steady state if and only if its zero set is a siphon.

The hypothesis that every species occurs in some complex is added to Lemma 2.3 of the source, which does not state it. Without it the 'if' direction fails. Take species $A,B,C$, the reactions $A\to B$ and $B\to A$ with both rate constants $1$, and $\gamma=(1,2,0)$. The zero set $\{C\}$ is a siphon, because no complex contains $C$, but $\dot A=-A+B=1$ at $\gamma$, so $\gamma$ is not a steady state.

## Proof sketch

The forward direction is [Zero set of a boundary steady state is a siphon](zero-set-of-a-boundary-steady-state-is-a-siphon.md). For the converse, let the zero set $Z$ of $\gamma$ be a siphon. Some species of $Z$ occurs in some complex, and that complex vanishes at $\gamma$. The siphon condition says that every reactant complex of a reaction into a complex with a species of $Z$ also contains a species of $Z$. For strongly connected networks every complex can be chained back through the network to that complex, so every complex vanishes at $\gamma$. Then every monomial on the right-hand side of the dynamics vanishes at $\gamma$, and $\gamma$ is a steady state with a zero coordinate.

## Depends on

- [Is Siphon](siphon-prime-decomposition/is-siphon.md)

## Proof depends on

- [Zero set of a boundary steady state is a siphon](zero-set-of-a-boundary-steady-state-is-a-siphon.md)

## Sources

- Anne Shiu and Bernd Sturmfels, "Siphons in Chemical Reaction Networks", *Bulletin of Mathematical Biology* 72 (2010), 1448–1463, <https://doi.org/10.1007/s11538-010-9502-y>. Preprint version: arXiv:0904.4529 (2009), Lemma 2.3; published in Bulletin of Mathematical Biology 72 (2010), <https://doi.org/10.48550/arXiv.0904.4529>.
