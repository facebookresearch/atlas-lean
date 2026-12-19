# Nonnegativity of trace polynomials on symmetric matrices of all sizes is undecidable

No algorithm decides whether a polynomial in traces of powers of several matrix variables is nonnegative on all tuples of real symmetric matrices of every size, even using only the traces of second, fourth and sixth powers; with normalized traces the problem becomes decidable.

**Setting (Acevedo, Blekherman, Debus and Riener).** For a variable $X$, $\operatorname{Tr}(X^m)$ denotes a formal trace symbol. A *trace polynomial* in the variables $X_1, \dots, X_k$ is a polynomial expression in the formal symbols $\operatorname{Tr}(X_i^m)$, $1 \le i \le k$, $m \ge 1$; it is evaluated on square matrices of any common size by replacing each symbol with the trace of the corresponding power. A trace polynomial $f$ is *nonnegative* if $f(A_1, \dots, A_k) \ge 0$ for all real symmetric matrices $A_1, \dots, A_k$ of all sizes $n \times n$, $n \ge 1$. The input of the decision problem is $k$ and the trace polynomial $f$, given explicitly with rational coefficients.

**Theorem (Acevedo, Blekherman, Debus and Riener).** The following problem is undecidable: given a positive integer $k$ and a trace polynomial $f(X_1, \dots, X_k)$, is $f(M_1, \dots, M_k) \ge 0$ for all real symmetric matrices $M_1, \dots, M_k$ of all sizes? The problem remains undecidable when only the symbols $\operatorname{Tr}(X_i^2)$, $\operatorname{Tr}(X_i^4)$, $\operatorname{Tr}(X_i^6)$ occur (Theorem 6.2 of arXiv:2303.09512v2).

For matrices of one fixed size the problem is decidable, by Artin's solution of Hilbert's seventeenth problem as the source recalls. If the trace is replaced by the normalized trace $\frac{1}{n}\operatorname{Tr}(A)$ of an $n \times n$ matrix, nonnegativity on symmetric matrices of all sizes [is decidable](nonnegativity-of-normalized-trace-polynomials-is-decidable.md) (Theorem 6.5 of the source).

## Proof sketch

Since $\operatorname{Tr}(A^m) = p_m(\lambda)$ is the $m$-th power sum of the eigenvalues of $A$, nonnegativity of a trace polynomial is nonnegativity of a polynomial in power sums of $k$ groups of variables of arbitrary lengths. After normalizing homogeneous polynomials, this becomes nonnegativity of a polynomial on $(\Pi_3)^k$, where $\Pi_3$ is the closure of the union over $n$ of the images of the probability simplex under $(p_2, p_3)$, the limit Vandermonde cell. On the probability simplex, where $p_1 = 1$, Newton's identities give $2e_2 = 1 - p_2$ and $6e_3 = 1 - 3p_2 + 2p_3$, an affine change of coordinates from $(p_2, p_3)$ to $(2e_2, 6e_3)$, and the proof works in the latter coordinates. The proof of Theorem 6.2 restricts to multihomogeneous trace polynomials in $\operatorname{Tr}(X_i^2)$, $\operatorname{Tr}(X_i^4)$, $\operatorname{Tr}(X_i^6)$, whose nonnegativity is that of the associated product symmetric function on the $k$-fold product $\Delta^k$ of the infinite probability simplex, and so contains the undecidable problem of nonnegativity of multihomogeneous product symmetric functions on $\Delta^k$ (Theorem 6.6).

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Nonnegativity of multihomogeneous product symmetric functions on products of the infinite simplex is undecidable](nonnegativity-of-product-symmetric-functions-on-simplices-is-undecidable.md)
- [Newton's identities for absolutely summable sequences](../../../../Analysis/sequences-and-series/power-series/newton-s-identities-for-summable-sequences/ramanujan-part1-ch3-entry11-corollary-ne-2.md)

## Sources

- J. Acevedo, G. Blekherman, S. Debus and C. Riener, "The Wonderful Geometry of the Vandermonde map", *Foundations of Computational Mathematics* 26(4):2005–2051, 2026 (online 2025), doi:[10.1007/s10208-025-09718-6](https://doi.org/10.1007/s10208-025-09718-6); read as arXiv:2303.09512v2 ([arXiv](https://arxiv.org/abs/2303.09512v2)), whose numbering is used: the definitions of Section 6, Theorem 6.2 with its proof in Section 6.1, and Remark 6.3.
