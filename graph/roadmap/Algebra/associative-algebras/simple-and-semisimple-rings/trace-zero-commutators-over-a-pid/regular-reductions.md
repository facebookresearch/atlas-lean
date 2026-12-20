# Trace-zero commutators with prescribed centralizer dimensions after reduction

Let $R$ be a commutative principal ideal domain and $n\ge 3$. For any coefficient ring $S$ under consideration, $M_n(S)$ is the algebra of square matrices of size $n$, and $\mathfrak{sl}_n(S)$ is its submodule of matrices with trace zero. For a maximal ideal $\mathfrak p$ of $R$, put $k_{\mathfrak p}=R/\mathfrak p$ and write $\overline T_{\mathfrak p}$ for the entrywise reduction of $T\in M_n(R)$ in $M_n(k_{\mathfrak p})$.

For a field $k$ and $U\in M_n(k)$, write

$$
Z_k(U)=\{V\in M_n(k):VU=UV\},\qquad Z_k^0(U)=Z_k(U)\cap\mathfrak{sl}_n(k).
$$

These are vector spaces over $k$. A scalar matrix over $k$ means a multiple of the identity matrix by an element of $k$.

**Theorem (Stasinski).** Given $A\in\mathfrak{sl}_n(R)$, there exist $X,Y\in\mathfrak{sl}_n(R)$ with

$$
A=XY-YX
$$

such that the following hold for the same $X$:

1. At every maximal ideal $\mathfrak p$ of $R$, one has $\dim_{k_{\mathfrak p}} Z_{k_{\mathfrak p}}(\overline X_{\mathfrak p})=n$.
2. At each such $\mathfrak p$ for which $\overline A_{\mathfrak p}$ is nonscalar, one also has $\dim_{k_{\mathfrak p}} Z_{k_{\mathfrak p}}^0(\overline X_{\mathfrak p})=n-1$.

The test for the second conclusion concerns the reduction of $A$; both dimensions concern the reduction of $X$.

## Depends on

- [Principal ideal ring and principal ideal domain](../../../../RingTheory/factorization-domains/principal-ideal-ring.md) gives the assumption on $R$: it is an integral domain and each ideal is principal.
- [Maximal ideal of a commutative ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md) specifies the ideals used in reduction; [An ideal of a commutative ring with identity is maximal iff the quotient is a field](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/maximal-ideal-field.md) gives the fields over which the dimensions are taken.
- The ring commutator is the difference of the two ordered products (`Ring.lie_def`); over each residue field the centralizer of a single matrix (`Subalgebra.centralizer` applied to its singleton) gives $Z_k(U)$, and imposing vanishing diagonal sum (`Matrix.trace`) gives $Z_k^0(U)$.

## Proof depends on

- For a nonzero scalar target of trace zero, $n\cdot 1_R=0$, and Lemma 4.1 gives a trace-zero commutator representation whose first matrix is a nilpotent Jordan block, regular after every reduction.
- For a nonscalar target, the Laffey–Reams form as recalled by Stasinski, together with Lemmas 5.1 and 3.3, gives a trace-zero $X$ satisfying the trace equations and the two required regularity conditions on its reductions.
- Proposition 2.4 yields a trace-zero solution for $Y$ over the localization at a maximal ideal when the reduction of $A$ is nonscalar; the proof of Theorem 5.3 treats scalar reductions separately by clearing denominators and reducing their exponent.
- With $X$ fixed, [Membership is detected at the maximal ideals](../../../../RingTheory/ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/mem-of-forall-mem-localized-at-maximal.md) applies to the image of $Y\mapsto XY-YX$ on trace-zero matrices and turns local solvability into a solution over $R$.

## Expansion

Formalize the two residue-field centralizers and construct one pair of trace-zero matrices satisfying the commutator equation and both dimension conditions simultaneously.

## Related results

- [A trace-zero matrix as a commutator of two matrices in a prescribed hyperplane](https://github.com/facebookresearch/atlas-lean/blob/2e14ecdd249a331598483e421d9e253229765c3e/graph/roadmap/Algebra/associative-algebras/simple-and-semisimple-rings/commutators-from-a-matrix-hyperplane/trace-zero-commutator.md) imposes a chosen linear hyperplane on both inputs over a field with more than three elements.
- [Values of a multilinear polynomial on two-by-two matrices](https://github.com/facebookresearch/atlas-lean/blob/46b579f89cfe57989c81e8a649757b587609320a/graph/roadmap/Algebra/associative-algebras/simple-and-semisimple-rings/multilinear-images-on-two-by-two-matrices/images-over-a-field.md) concerns unrestricted inputs in a two-by-two matrix algebra over a field, not the residue-field dimensions above.

## Sources

- Alexander Stasinski, [*Commutators of trace zero matrices over principal ideal rings*](https://doi.org/10.1007/s11856-018-1762-5), *Israel Journal of Mathematics* **228** (2018), no. 1, 211–227; Zbl 1402.15023. Locators for [arXiv:1607.07205v2](https://arxiv.org/pdf/1607.07205v2): conventions and the two centralizers on pp. 1–3; Proposition 2.4 on p. 4; Lemmas 3.3 and 4.1 on pp. 6 and 7; the PID convention and Lemma 5.1 on pp. 8–9; Theorem 5.3 and its proof on pp. 10–11.
- For the Lean operations only: [`Ring.lie_def`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Commute.lean#L253), [`Subalgebra.centralizer`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Subalgebra/Basic.lean#L970) and [`Matrix.trace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Trace.lean#L42).
