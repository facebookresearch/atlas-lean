# A generator survives in a finite quotient exactly when an augmented Dowling geometry is entropic

Let $P=\langle S\mid R\rangle$ present a group $G$, with a marked generator $s\in S$. Use a symmetric triangular presentation, putting the presentation in that form as in §3 of Kühne and Yashfe. Scramble it by Construction 6.16 and apply Construction 6.8 to that scrambling and $s$. Write $P''=\langle S''\mid R''\rangle$ for the resulting augmented presentation. The family used here is $\mathcal M_{S'',R''}$, **not** the family subordinate to $P$.

**Theorem (Kühne and Yashfe).** There is a homomorphism $\varphi:G\to H$ to a finite group with $\varphi(s)\ne 1$ if and only if at least one matroid in $\mathcal M_{S'',R''}$ is entropic. Equivalently, the group condition asks for a finite quotient in which $s$ survives: one can take the image of $\varphi$.

For the forward direction the finite image acts on itself by left multiplication. Its permutation matrices distinguish $s$ from the identity; after augmentation, the matrix representation yields a multilinear, hence entropic, member of the family. Conversely, an entropic member gives a permutation representation separating the generator symbols of its presentation. Pulling it back to the augmented group distinguishes the symbol for $z_1$ from the symbol for $s z_1 s$. If $s$ mapped to the identity, these images would coincide.

## Depends on

- [Subordinate families of partial Dowling geometries](subordinate-dowling-geometries.md)
- [Entropic matroids](entropic-matroids.md)
- [Group homomorphisms](../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)
- [Quotient groups](../../../GroupTheory/group-basics/quotient-group.md)

## Proof depends on

- [Entropic partial Dowling geometries separate the generators](entropic-dowling-geometries-separate-generators.md)
- [Multilinear matroids](multilinear-matroids.md)

## Sources

- Lukas Kühne and Geva Yashfe, “On entropic and almost multilinear representability of matroids,” *Duke Mathematical Journal* 175 (2026), no. 8, 1363–1451, [doi:10.1215/00127094-2025-0047](https://doi.org/10.1215/00127094-2025-0047). [Theorems 7.1 and 7.2 of arXiv:2206.03465v3](https://arxiv.org/html/2206.03465v3#S7), with Constructions 6.8 and 6.16, Propositions 6.10 and 6.12, and Theorems 4.5 and 5.4.
