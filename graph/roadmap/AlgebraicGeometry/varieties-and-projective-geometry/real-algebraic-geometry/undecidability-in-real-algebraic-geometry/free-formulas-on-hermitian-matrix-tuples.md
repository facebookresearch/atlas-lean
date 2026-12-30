# Free formulas and their truth at a matrix size

Let $\mathbb C\langle x_1, \ldots, x_n \rangle$ be the algebra of polynomials in noncommuting variables $x_1, \ldots, x_n$, with the involution that fixes each $x_i$ and acts on scalars by complex conjugation. A Hermitian $d \times d$ matrix polynomial $p$, a $d \times d$ matrix over this algebra equal to its conjugate transpose, can be evaluated at a tuple $A = (A_1, \ldots, A_n)$ of Hermitian $s \times s$ complex matrices, giving a Hermitian $ds \times ds$ matrix $p(A)$. For each size $s \ge 1$ put

$$
W_s(p) = \{A : p(A) \succeq 0\}, \qquad O_s(p) = \{A : p(A) \succ 0\},
$$

the tuples at which $p(A)$ is positive semidefinite, respectively positive definite.

A *free formula* is built from the atomic conditions "$A \in W(p)$" and "$A \in O(p)$" by Boolean connectives and by quantifiers over tuples of Hermitian matrices. Interpreted at a size $s$, every quantified variable ranges over Hermitian $s \times s$ matrices and each atomic condition means membership in $W_s(p)$ or $O_s(p)$, so a closed free formula is either true or false at each size. So that a formula is a finite object, the coefficients of its polynomials are taken in the Gaussian rationals $\mathbb Q(i)$: the source works with complex coefficients and does not say how the formulas given to its decision problem are presented. The source also uses free formulas without a formal grammar.

## Depends on

None.

## Sources

- T. Drescher, T. Netzer and A. Thom, *On projections of free semialgebraic sets*, Advances in Geometry 23(2) (2023), 207–214, doi:10.1515/advgeom-2022-0021 (not read; unverified); read in arXiv:1709.08424v1, whose numbering is used: §1, pp. 2–3; §2, pp. 4–5. <https://arxiv.org/abs/1709.08424v1>
