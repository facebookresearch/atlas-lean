# Blichfeldt's theorem

This page records the classical lattice pigeonhole fact behind the BLICHFELDT search problem. It asks when a measurable subset of $\mathbb R^n$ must contain two distinct points whose difference lies in a given full-rank integer lattice.

For a full-rank basis $B\in\mathbb Z^{n\times n}$, whose $n$ columns are linearly independent integer vectors, let $\mathcal L=B\mathbb Z^n$ be the lattice it generates. The determinant $\det\mathcal L=|\det B|$ is the volume of the fundamental parallelepiped $B\cdot[0,1)^n$ of $\mathcal L$. For a measurable set $S\subseteq\mathbb R^n$, $\mathrm{vol}(S)$ denotes its $n$-dimensional (Lebesgue) volume.

**Theorem.** Let $B\in\mathbb Z^{n\times n}$ be a full-rank basis and $\mathcal L=B\mathbb Z^n$. Then if $S\subseteq\mathbb R^n$ is measurable with $\mathrm{vol}(S)>\det\mathcal L$, there are $x\ne y\in S$ with $x-y\in\mathcal L$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Katerina Sotiraki, Manolis Zampetakis and Giorgos Zirdelis, "PPP-Completeness with Connections to Cryptography", FOCS (2018), arXiv:1808.06407. The source states this as Theorem "Blichfeldt's Theorem" in its lattice preliminaries and credits it to Blichfeldt (1914).
