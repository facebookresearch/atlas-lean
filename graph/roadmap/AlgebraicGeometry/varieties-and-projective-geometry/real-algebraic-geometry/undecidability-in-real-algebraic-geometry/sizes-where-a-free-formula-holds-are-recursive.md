# The sizes at which a free closed formula holds form a recursive set

For each fixed free closed formula, an algorithm decides, given a matrix size, whether the formula holds for matrices of that size.

**Setting (Drescher, Netzer and Thom).** Let $\mathbb{C}\langle x_1, \dots, x_n\rangle$ be the algebra of polynomials in non-commuting variables, with the involution fixing each $x_i$ and conjugating scalars, and let $\mathbb{M}_d(\mathbb{C}\langle x_1, \dots, x_n\rangle)_h$ be the Hermitian $d \times d$ matrix polynomials. Such a $p$ can be evaluated at any tuple $(A_1, \dots, A_n)$ of Hermitian $s \times s$ complex matrices, the result being a Hermitian $ds \times ds$ matrix; set $W_s(p) = \{A : p(A) \succeq 0\}$ and $O_s(p) = \{A : p(A) \succ 0\}$ (positive semidefinite, respectively positive definite). A *free formula* is a first-order formula whose atomic formulas are the conditions $A \in W(p)$ and $A \in O(p)$, combined by Boolean connectives and quantifiers over tuples of Hermitian matrices (the source uses this notion without a formal grammar); for a fixed size $s$ every quantified variable ranges over Hermitian $s \times s$ matrices, so a closed free formula $\varphi$ is either true or false at each size $s$. So that inputs are finite objects, the coefficients of the polynomials in an input formula are taken in the Gaussian rationals $\mathbb{Q}(i)$: the source names no coefficient field for its decision problem, and the formulas expressing unitary representations of finitely presented groups, with a unitary matrix written as $A + iB$ for Hermitian $A, B$, need no other coefficients.

**Theorem (Drescher, Netzer and Thom).** For every free closed formula $\varphi$, the set

$$
\mathcal{I}_\varphi = \{s \in \mathbb{N} : \varphi \text{ holds for matrices of size } s\}
$$

is recursive (Remark 2.2 of arXiv:1709.08424v1).

## Remarks

The source's claims beyond the statement above. Remark 2.2 continues: "Since each recursive set is representable in Peano arithmetic, there exists a formula $\psi$ in the first order language of arithmetic, such that for any $s \in \mathbb{N}$, $s \in \mathcal{I}_{\varphi} \Leftrightarrow \text{PA} \vdash \psi(s)$, $s \notin \mathcal{I}_{\varphi} \Leftrightarrow \text{PA} \vdash \neg \psi(s)$, where PA denotes the Peano axioms for arithmetic. The statement $\exists s\psi$ however will sometimes be independent from PA, which is a direct consequence of Theorem 2.1." Theorem 2.1 is [the undecidability across sizes](free-formula-at-some-matrix-size-is-undecidable.md).

## Proof sketch

At a fixed size $s$, every quantified variable ranges over Hermitian $s \times s$ matrices, so the formula becomes a first-order formula over the real closed field $\mathbb{R}$, to which quantifier elimination applies: the quantifier-free formula it produces can be evaluated, and it holds exactly when the original one does.

## Proof depends on

- [Quantifier elimination yields quantifier-free formulas](../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/is-qf-qe.md)
- [Quantifier elimination preserves truth](../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/holds-qe.md)

## Sources

- T. Drescher, T. Netzer and A. Thom, "On projections of free semialgebraic sets", *Advances in Geometry* 23(2):207–214, 2023, doi:[10.1515/advgeom-2022-0021](https://doi.org/10.1515/advgeom-2022-0021); read as arXiv:1709.08424v1 ([arXiv](https://arxiv.org/abs/1709.08424v1)), whose numbering is used: the setting of Section 1 and Remark 2.2.
