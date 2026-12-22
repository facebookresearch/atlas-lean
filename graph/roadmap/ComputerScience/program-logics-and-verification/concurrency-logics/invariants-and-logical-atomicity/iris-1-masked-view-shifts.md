# Masked view shifts in Iris 1.0

For Iris 1.0 assertions $P,Q$ and masks $A,B$, let $\mathrm{vs}_{A,B}(Q)$ denote the primitive view shift to $Q$ from mask $A$ to mask $B$. The binary view shift is defined by

$$
\mathrm{VS}_{A,B}(P,Q)\;=\;\bigl(P\mathrel{{}^{A}\!\!\Rrightarrow^{B}}Q\bigr)
\;\triangleq\;\square\bigl(P\Rightarrow\mathrm{vs}_{A,B}(Q)\bigr).
$$

This is a pure assertion: it does not itself claim resources. It permits a change of local resources from $P$ to $Q$ with the physical state fixed. The invariants required to hold before the change are those in $A$; afterwards they are those in $B$. The two masks need not be disjoint. The single-mask notation $P\Rrightarrow_A Q$ abbreviates $\mathrm{VS}_{A,A}(P,Q)$.

## Depends on

- [Assertions in Iris 1.0](iris-1-assertions.md)
- [Invariants and masks in Iris 1.0](iris-1-invariants-and-masks.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. In Iris 1.0, the transitivity rule for successive shifts through masks $A,B,C$ requires $B\subseteq A\cup C$ (POPL, Figure 9, VSTRANS). The corresponding restriction is absent in Iris 3.x (JFP, §8.1, p. 62).

## Expansion

Define the erasure relation and the primitive $\mathrm{vs}_{A,B}$ in the Iris 1.0 model. Specify the quantification over world extensions, positive step indices, resource frames and masks disjoint from $A\cup B$, and how the update preserves the physical state.

## Sources

- R. Jung, D. Swasey, F. Sieczkowski, K. Svendsen, A. Turon, L. Birkedal and D. Dreyer, [*Iris: Monoids and Invariants as an Orthogonal Basis for Concurrent Reasoning (Technical Appendix)*](https://plv.mpi-sws.org/iris/appendix.pdf), 2 February 2015, §6, p. 11 (binary view shift), and §4.2, pp. 8-9 (erasure and primitive view shift).
- R. Jung, D. Swasey, F. Sieczkowski, K. Svendsen, A. Turon, L. Birkedal and D. Dreyer, [*Iris: Monoids and Invariants as an Orthogonal Basis for Concurrent Reasoning*](https://iris-project.org/pdfs/2015-popl-iris1-final.pdf), POPL 2015, authors’ copy, §2, p. 4, Figure 4 and the paragraph before §3 (view shifts and purity), and §4, p. 7, Figures 8-9 and the discussion of mask changes (two masks and the equal-mask abbreviation).
- R. Jung, R. Krebbers, J.-H. Jourdan, A. Bizjak, L. Birkedal and D. Dreyer, [*Iris from the ground up: A modular foundation for higher-order concurrent separation logic*](https://people.mpi-sws.org/~dreyer/papers/iris-ground-up/paper.pdf), *Journal of Functional Programming* 28, e20 (2018), §8.1, p. 62 (comparison of mask restrictions only).
