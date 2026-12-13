# Fujita's unit-subduced-cycle-index (USCI) theorem

For a skeleton whose sites split into coset representations of its point group, the number of isomers with each prescribed symmetry is obtained by multiplying the vector of subduced-cycle-index fixed-point counts by the inverse of the group's table of marks.

Let $G$ be a finite group (the point group of a skeleton) acting on a finite set $X$ of sites, and let $K_1,\dots,K_s$ be representatives of the conjugacy classes of subgroups of $G$, ordered by nondecreasing order, with $K_1=\{e\}$ and $K_s=G$. Every transitive $G$-set is isomorphic to a coset representation $G/K_j$ for a unique $j$, so $X\cong\bigsqcup_{\alpha}G/K_{j_\alpha}$. Let $M$ be the table of marks of $G$ for this ordering, as in [Table of marks of a finite group](../../../GroupTheory/permutation-groups/group-actions/table-of-marks.md): $M_{ij}$ is the number of fixed points of $K_i$ on $G/K_j$, and $M$ is upper triangular with positive diagonal, hence invertible over $\mathbb Q$. For a subgroup $H\le G$ the restriction of $G/K_j$ to $H$ splits into $H$-orbits; the *unit subduced cycle index* is $\mathrm{USCI}(G/K_j\downarrow H)=\prod_{O}s_{\lvert O\rvert}$, the product over the $H$-orbits $O$ of $G/K_j$. Let $L$ be a finite set of achiral ligand types and, for each content $\theta$ (multiplicity of each ligand), let $\Omega_\theta$ be the ligand assignments $f:X\to L$ of content $\theta$, with $G$ acting by $f\mapsto f\circ g^{-1}$, as in [Ligand assignments for a molecular skeleton](ligand-assignments-for-molecular-skeleton.md).

**Theorem.** For each $i$, the number $F_i(\theta)$ of $f\in\Omega_\theta$ fixed by $K_i$ is the coefficient of $x^\theta$ in

$$\prod_\alpha\mathrm{USCI}\big(G/K_{j_\alpha}\downarrow K_i\big)\Big|_{s_d=\sum_{\ell\in L}x_\ell^d}.$$

Let $A_j(\theta)$ be the number of $G$-orbits on $\Omega_\theta$ (isomers of content $\theta$) whose point stabilizers are conjugate to $K_j$. Then

$$\big(F_1(\theta),\dots,F_s(\theta)\big)=\big(A_1(\theta),\dots,A_s(\theta)\big)\,M^{\mathsf T},\qquad\text{equivalently}\qquad A(\theta)=F(\theta)\,(M^{\mathsf T})^{-1},$$

with $A_j(\theta)\in\mathbb Z_{\ge0}$. Summing over $j$ recovers the total isomer count of the [Ruch–Hässelbarth–Richter theorem](ruch-hasselbarth-richter-double-coset-theorem.md).

## Context

Research-level mathematical chemistry. Fujita's USCI method refines Pólya counting by symmetry: it enumerates isomers of each subsymmetry, separating, for instance, achiral from chiral derivatives of a skeleton, and is built from Burnside's table of marks.

## Depends on

- [Ligand assignments for a molecular skeleton](ligand-assignments-for-molecular-skeleton.md)
- [Table of marks of a finite group](../../../GroupTheory/permutation-groups/group-actions/table-of-marks.md)
- [Ruch–Hässelbarth–Richter double coset theorem for isomer enumeration](ruch-hasselbarth-richter-double-coset-theorem.md)

## Proof depends on

- [Ruch–Hässelbarth–Richter double coset theorem for isomer enumeration](ruch-hasselbarth-richter-double-coset-theorem.md)

## Proof sketch

A map is fixed by $K_i$ iff it is constant on the $K_i$-orbits of $X$, and the $K_i$-orbits of $X$ are the union over $\alpha$ of the $K_i$-orbits of $G/K_{j_\alpha}$, which gives the generating function for $F_i$. For the second formula, decompose $\Omega_\theta$ into $G$-orbits; an orbit with stabilizer conjugate to $K_j$ is isomorphic to $G/K_j$ and contributes $M_{ij}$ fixed points of $K_i$, so $F_i=\sum_jA_jM_{ij}$. Upper-triangularity holds because $M_{ij}\ne0$ forces $\lvert K_i\rvert\le\lvert K_j\rvert$, since $K_i$ fixes a point of $G/K_j$ only if $K_i$ is conjugate to a subgroup of $K_j$, and $M_{jj}=[N_G(K_j):K_j]>0$.

## Sources

- Shinsaku Fujita, *Subduction of coset representations. An application to enumeration of chemical structures with achiral and chiral ligands*, Journal of Mathematical Chemistry 5 (1990), no. 2, 121–156 (the theorem and page locators within the article were not checked against a copy). <https://doi.org/10.1007/bf01166424>
