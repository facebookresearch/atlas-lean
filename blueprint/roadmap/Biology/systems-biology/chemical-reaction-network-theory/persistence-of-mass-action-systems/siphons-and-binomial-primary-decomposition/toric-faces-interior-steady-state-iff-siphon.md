# Toric faces: interior steady state iff siphon

This page is about toric (complex-balanced) mass-action systems started at a positive initial condition. It asks which faces of the invariant polyhedron through that initial condition have a steady state in their relative interior.

Let $G$ be a chemical reaction network on species $c_1,\dots,c_s$ with complexes $c^{y_1},\dots,c^{y_n}$ (monomials) and mass-action dynamics $\dot c=\sum_{c^{y_i}\to c^{y_j}}\kappa_{ij}c^{y_i}(y_j-y_i)$ with rate constants $\kappa_{ij}>0$. Here $y_i=(y_{i1},\dots,y_{is})$ is the exponent vector of the $i$-th complex, $c^{y_i}=c_1^{y_{i1}}\cdots c_s^{y_{is}}$, the sum runs over the reactions $c^{y_i}\to c^{y_j}$ (the directed edges of $G$), and the complex $c^{y_i}$ contains $c_a$ when $y_{ia}>0$. Write $[s]=\{1,\dots,s\}$. A nonempty $Z\subseteq[s]$ is a **siphon** if for every $z\in Z$ and every reaction $c^{y_i}\to c^{y_j}$ whose product complex contains $c_z$, the reactant complex $c^{y_i}$ contains some $c_a$ with $a\in Z$. Being a siphon does not depend on the rate constants.

A **steady state** is a point $c\in\mathbb R^s_{\ge0}$ (all coordinates nonnegative) at which the right-hand side of the mass-action dynamics is zero. The system is a **toric (complex-balanced) dynamical system** if the rate constants are such that some positive $c\in\mathbb R^s_{>0}$ satisfies $\sum_{j:\,c^{y_i}\to c^{y_j}}\kappa_{ij}c^{y_i}=\sum_{k:\,c^{y_k}\to c^{y_i}}\kappa_{ki}c^{y_k}$ for every complex $c^{y_i}$. The **stoichiometric subspace** is the span of the vectors $y_j-y_i$ over all reactions $c^{y_i}\to c^{y_j}$. For a positive initial condition $c^{(0)}\in\mathbb R^s_{>0}$, let $\mathcal P_{c^{(0)}}=(c^{(0)}+\text{stoichiometric subspace})\cap\mathbb R^s_{\ge0}$ be the invariant polyhedron and, for $Z\subseteq[s]$, let $F_Z=\{c\in\mathcal P_{c^{(0)}}:c_i=0\ \forall i\in Z\}$ be the corresponding (possibly empty) face. The relative interior of $F_Z$ is its interior inside its affine hull.

**Lemma.** Consider a toric (complex-balanced) dynamical system with positive initial condition $c^{(0)}$, and let $Z\subseteq[s]$. If $Z$ is nonempty, $F_Z\ne\emptyset$ and $Z=\{i:c_i=0\ \text{for all}\ c\in F_Z\}$, then $F_Z$ contains a steady state in its relative interior if and only if $Z$ is a siphon.

This lemma restricts Lemma 2.4 of the source, which prints "a face $F_{Z}$ of the invariant polyhedron $\mathcal{P}_{c^{(0)}}$ contains a steady state in its interior if and only if $Z$ is a siphon" with no condition on $Z$. For $A\rightleftarrows B$ and $c^{(0)}=(1,1)$ that form fails twice: the face of $Z=\emptyset$ is the whole polyhedron, with the positive steady state in its relative interior, although $\emptyset$ is no siphon, and $Z=\{A,B\}$ is a siphon whose face is empty.

## Depends on

- [Is Siphon](siphon-prime-decomposition/is-siphon.md)

## Proof depends on

None.

## Sources

- Anne Shiu and Bernd Sturmfels, "Siphons in Chemical Reaction Networks", *Bulletin of Mathematical Biology* 72 (2010), 1448–1463, <https://doi.org/10.1007/s11538-010-9502-y>. Preprint version: arXiv:0904.4529 (2009), Lemma 2.4; published in Bulletin of Mathematical Biology 72 (2010), <https://doi.org/10.48550/arXiv.0904.4529>.
