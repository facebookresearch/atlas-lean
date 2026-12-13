# Ruch's chirality majorization theorem

For an achiral molecular skeleton carrying achiral ligands, the number of enantiomeric pairs with ligand partition $\lambda$ is a character multiplicity that can only grow when $\lambda$ is replaced by a partition it dominates; so chirality, once possible, persists under refinement of the ligand content.

Let $X=\{1,\dots,n\}$ be the sites of a skeleton, $G\le S_n$ the permutations induced by all its symmetry operations, and $G^+\le G$ those induced by proper rotations; assume the skeleton is achiral, $[G:G^+]=2$, and let $\varepsilon:G\to\{\pm1\}$ be the character with kernel $G^+$. For a partition $\lambda\vdash n$ let $\Omega_\lambda$ be the ligand assignments $f:X\to L$ of content $\lambda$ as in [Ligand assignments for a molecular skeleton](ligand-assignments-for-molecular-skeleton.md), all ligands achiral. An assignment $f$ is *chiral* if its $G$-orbit splits into two $G^+$-orbits (equivalently its stabilizer in $G$ lies in $G^+$); the two $G^+$-orbits are its enantiomers. Let $\chi(\lambda)$ be the number of enantiomeric pairs, that is the number of $G$-orbits on $\Omega_\lambda$ that are chiral. For partitions write $\mu\trianglelefteq\lambda$ for the [dominance order](../../../Combinatorics/integer-partitions/young-diagrams-statistics/compositions-conjugate-partitions-and-dominance/dominates.md): $\mu_1+\dots+\mu_k\le\lambda_1+\dots+\lambda_k$ for all $k$.

**Theorem.**

1. $\chi(\lambda)=\langle\varepsilon,\pi_\lambda|_G\rangle_G=\frac1{\lvert G\rvert}\sum_{g\in G}\varepsilon(g)\,\lvert\{f\in\Omega_\lambda:f\circ g=f\}\rvert$, where $\pi_\lambda$ is the permutation character of $S_n$ on $S_n/S_\lambda\cong\Omega_\lambda$.
2. (Ruch–Schönhofer) For $\lambda,\mu\vdash n$, the permutation representation $\mathbb C[S_n/S_\lambda]$ is isomorphic to a subrepresentation of $\mathbb C[S_n/S_\mu]$ if and only if $\mu\trianglelefteq\lambda$.
3. Consequently, if $\mu\trianglelefteq\lambda$ then $\chi(\mu)\ge\chi(\lambda)$. In particular the set of ligand partitions admitting chiral molecules is a down-set for dominance, and it always contains $(1^n)$: for pairwise distinct ligands $G$ acts freely, so $\chi\big((1^n)\big)=n!/\lvert G\rvert>0$.

## Context

Graduate mathematical chemistry. Ruch's chirality theory classifies when chirality functions and enantiomers exist for a skeleton in terms of ligand partitions; Ruch also contrasted shoe-like chirality, where the chiral realizations of a skeleton split consistently into left- and right-handed families, with potato-like chirality, where no such splitting exists; the monotonicity theorem here underlies his partition analysis. The comparison theorem for permutation modules of Young subgroups is due to Ruch and Schönhofer.

## Depends on

- [Ligand assignments for a molecular skeleton](ligand-assignments-for-molecular-skeleton.md)
- [Dominance order on partitions](../../../Combinatorics/integer-partitions/young-diagrams-statistics/compositions-conjugate-partitions-and-dominance/dominates.md)
- [Ruch–Hässelbarth–Richter double coset theorem for isomer enumeration](ruch-hasselbarth-richter-double-coset-theorem.md)

## Proof depends on

- [Ruch–Hässelbarth–Richter double coset theorem for isomer enumeration](ruch-hasselbarth-richter-double-coset-theorem.md)
- [Burnside's lemma: counting orbits by fixed points](../../../GroupTheory/permutation-groups/group-actions/burnside-lemma.md)
- [Kostka numbers: decomposition of the permutation modules into Specht modules](../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/kostka-decomposition-of-permutation-modules.md)

## Proof sketch

(1) By Burnside's lemma for $G$ and for $G^+$, $\lvert G^+\backslash\Omega_\lambda\rvert-\lvert G\backslash\Omega_\lambda\rvert=\frac1{\lvert G\rvert}\sum_{g}\varepsilon(g)\,\mathrm{fix}(g)$, and the left side counts the $G$-orbits that split. (2) Young's rule decomposes $\pi_\lambda=\sum_{\nu}K_{\nu\lambda}\chi^\nu$ with Kostka numbers $K_{\nu\lambda}$; the containment $\pi_\lambda\le\pi_\mu$ coefficientwise is equivalent to $\mu\trianglelefteq\lambda$, by a chain of elementary moves transferring one box between rows and the monotonicity of Kostka numbers along such moves (the converse uses the coefficient of $\chi^{\lambda}$, which is $1$ in $\pi_\lambda$ and $0$ in $\pi_\mu$ unless $\mu\trianglelefteq\lambda$). (3) Restriction to $G$ preserves containment of representations, so the multiplicity of $\varepsilon$ is monotone. For $\lambda=(1^n)$ the action of $G$ is free, so every stabilizer is trivial and every orbit is chiral.

## Sources

- Ernst Ruch and Alfred Schönhofer, *Theorie der Chiralitätsfunktionen*, Theoretica Chimica Acta 19 (1970), no. 3, 225–287. <https://doi.org/10.1007/bf00532232>
