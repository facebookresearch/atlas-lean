# Self-duality of the PSD cone and generalized Schur complement equivalence

The cone $\mathbb{S}^n_+$ of real symmetric positive semidefinite $n \times n$ matrices is a proper self-dual cone under the Frobenius inner product $\langle X, Y \rangle = \operatorname{tr}(X Y)$, and a symmetric block matrix $\begin{pmatrix} A & B \\ B^\top & C \end{pmatrix}$ is positive semidefinite if and only if $C \succeq 0$, $(I - C C^+) B^\top = 0$, and $A - B C^+ B^\top \succeq 0$.

Let $n \ge 1$ and equip the space $\mathbb{S}^n$ of real symmetric $n \times n$ matrices with the Frobenius inner product $\langle X, Y \rangle := \operatorname{tr}(X Y)$.

**Properness and self-duality:** $\mathbb{S}^n_+$ is closed, convex, pointed, and has nonempty interior $\mathbb{S}^n_{++}$ (positive definite matrices). Its dual cone satisfies $(\mathbb{S}^n_+)^* = \mathbb{S}^n_+$: if $X, Y \in \mathbb{S}^n_+$ then $\operatorname{tr}(X Y) \ge 0$; conversely, if $\operatorname{tr}(X Y) \ge 0$ for all $Y \in \mathbb{S}^n_+$, testing rank-one matrices $Y = v v^\top \in \mathbb{S}^n_+$ yields $v^\top X v = \operatorname{tr}(X v v^\top) \ge 0$ for every $v \in \mathbb{R}^n$, so $X \in \mathbb{S}^n_+$.

**Generalized Schur complement equivalence (Albert's theorem):** For symmetric $A \in \mathbb{S}^p$, $C \in \mathbb{S}^q$, and $B \in \mathbb{R}^{p \times q}$, let $C^+$ denote the Moore–Penrose pseudoinverse of $C$. Then

$$
\begin{pmatrix} A & B \\ B^\top & C \end{pmatrix} \succeq 0 \quad \Longleftrightarrow \quad C \succeq 0,\quad (I - C C^+) B^\top = 0 \;\;(\text{i.e. } \operatorname{ran}(B^\top) \subseteq \operatorname{ran}(C)),\quad \text{and}\quad A - B C^+ B^\top \succeq 0.
$$

Proof of (2): evaluating $\begin{pmatrix} u \\ v \end{pmatrix}^\top \begin{pmatrix} A & B \\ B^\top & C \end{pmatrix} \begin{pmatrix} u \\ v \end{pmatrix} = u^\top A u + 2 u^\top B v + v^\top C v$ shows that $\inf_{v \in \mathbb{R}^q} (2 u^\top B v + v^\top C v)$ is finite for every $u$ iff $C \succeq 0$ and $B^\top u \in \operatorname{ran}(C)$ for all $u$, in which case minimizing at $v = -C^+ B^\top u$ yields the exact infimum $u^\top (A - B C^+ B^\top) u$. This extends the strictly definite Schur complement to boundary/singular SDP blocks needed for LMI graph implementations and IQC/PEP reductions.

## Depends on

- [The trace of a product of positive semidefinite matrices has nonnegative real part](../../../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/hadamard-s-inequality-and-determinant-bounds-for/trace-of-a-product-of-psd-matrices/trace-mul-nonneg-re.md)
- [The Schur complement of a positive definite block matrix is positive semidefinite](../../../../../LinearAlgebra/positive-definite-matrices/positive-definiteness-of-schur-complements/schur-complement-pos-semidef.md)

## Proof depends on

- [The trace of a product of positive semidefinite matrices has nonnegative real part](../../../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/hadamard-s-inequality-and-determinant-bounds-for/trace-of-a-product-of-psd-matrices/trace-mul-nonneg-re.md)
- [The Schur complement of a positive definite block matrix is positive semidefinite](../../../../../LinearAlgebra/positive-definite-matrices/positive-definiteness-of-schur-complements/schur-complement-pos-semidef.md)

## Sources

- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, Example 2.24 and Appendix A.5.5 (Schur complement for PSD matrices), [book site](https://web.stanford.edu/~boyd/cvxbook/).
- L. Vandenberghe and S. Boyd, "Semidefinite programming," *SIAM Review* 38(1):49–95, 1996, Section 2, [doi:10.1137/1038003](https://doi.org/10.1137/1038003).
