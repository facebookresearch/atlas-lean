# Black-box separations imply oracle separations

This page relates the query (black-box) versions of the TFNP subclasses to the usual circuit-described (white-box) classes. It asks what a separation between two decision-tree classes says about the white-box classes.

Let $X$ be one of the classes $\mathsf{PPP}$, $\mathsf{PPADS}$, $\mathsf{PPAD}$, $\mathsf{PLS}$, $\mathsf{SOPL}$, $\mathsf{EOPL}$, $\mathsf{UEOPL}$, with canonical problem $S$. Its decision-tree class is $X^{dt}=S^{dt}$, defined in [S-formulations and decision-tree classes S^dt](s-formulations-and-decision-tree-classes-s-dt.md). It is the set of total query search problems with an $S$-formulation of complexity $\mathrm{poly}(\log n)$.

The white-box class $X$ is the subclass of $\mathsf{TFNP}$ of problems that reduce in polynomial time to the white-box version of $S$. The input of that version is a boolean circuit that computes the neighbours (or values) of any node, so the search space is exponential in the input size. For an oracle $\mathcal O$, $X^{\mathcal O}$ is the class obtained when these circuits and reductions may query $\mathcal O$.

A separation $X^{dt}\not\subseteq Y^{dt}$ means that some problem of $X^{dt}$ is not in $Y^{dt}$. An oracle separation $X^{\mathcal O}\not\subseteq Y^{\mathcal O}$ means that this non-containment holds for some oracle $\mathcal O$.

**Theorem.** For two such classes $X$ and $Y$, a separation $X^{dt}\not\subseteq Y^{dt}$ implies an oracle separation $X^{\mathcal O}\not\subseteq Y^{\mathcal O}$ of the white-box classes.

## Depends on

- [The class TFNP](../../total-search-problems/tfnp.md)
- [S-formulations and decision-tree classes S^dt](s-formulations-and-decision-tree-classes-s-dt.md)

## Proof depends on

None.

## Sources

- Mika Göös, Alexandros Hollender, Siddhartha Jain, Gilbert Maystre, William Pires, Robert Robere and Ran Tao, "Separations in Proof Complexity and TFNP", FOCS (2022) and Journal of the ACM 71(4) (2024), arXiv:2205.02168. Introduction, subsection "Black-box separations", where the result is credited to Beame, Cook, Edmonds, Impagliazzo and Pitassi (1998).
