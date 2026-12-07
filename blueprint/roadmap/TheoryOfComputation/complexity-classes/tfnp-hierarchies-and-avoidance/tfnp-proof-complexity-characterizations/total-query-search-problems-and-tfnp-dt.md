# Total query search problems and TFNP^dt

This page sets up search problems whose inputs are very long bit strings that are read only through bit queries. It defines the query (black-box) analogue of the class TFNP, in which efficient algorithms are shallow decision trees.

A decision tree on $\{0,1\}^n$ queries single bits of its input $x$ and outputs the label of the leaf it reaches. $T(x)$ is that label, and the depth of $T$ is the largest number of queries on a root-to-leaf path. $\mathrm{poly}(\log n)$ means a quantity bounded by a polynomial in $\log n$.

**Definition.** A **total query search problem** is a sequence $R=(R_n)$ of relations $R_n\subseteq\{0,1\}^n\times O_n$, $O_n$ finite, such that every $x$ has some $o$ with $(x,o)\in R_n$; inputs are accessed only through bit queries. $R\in\mathsf{TFNP}^{dt}$ if each $o\in O_n$ has a verifier decision tree $T_o$ of depth $\mathrm{poly}(\log n)$ with $T_o(x)=1$ iff $(x,o)\in R_n$.

## Depends on

- [The class TFNP](../../total-search-problems/tfnp.md)

## Proof depends on

None.

## Sources

- Mika Göös, Alexandros Hollender, Siddhartha Jain, Gilbert Maystre, William Pires, Robert Robere and Ran Tao, "Separations in Proof Complexity and TFNP", FOCS (2022) and Journal of the ACM 71(4) (2024), arXiv:2205.02168. Section 2, Definition of a total (query) search problem and of $\mathsf{TFNP}^{dt}$ (also stated in the Introduction).
