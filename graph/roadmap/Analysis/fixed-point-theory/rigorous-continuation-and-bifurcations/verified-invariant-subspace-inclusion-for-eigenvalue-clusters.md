# Verified inclusion of invariant subspaces for eigenvalue clusters

Freezing $k$ rows of an approximate basis $\tilde{X}$ of an invariant subspace turns $AY = YM$ into a square nonlinear system; a Krawczyk-type interval inclusion then proves that a nearby $Y$ spans a $k$-dimensional invariant subspace of $A$ and that the corresponding $k \times k$ matrix $M$ carries $k$ eigenvalues of $A$, multiple or clustered ones included.

**Setting.** Let $1 \le k \le n$, let $A \in \mathbb{R}^{n \times n}$, $\tilde{X} \in \mathbb{R}^{n \times k}$, $\tilde{\lambda} \in \mathbb{R}$ and $R \in \mathbb{R}^{n \times n}$, and let $\mathbf{X} \in \mathbb{IR}^{n \times k}$ be an interval matrix (a box of $n \times k$ matrices). Choose a set $v \subseteq \{1, \dots, n\}$ of $k$ row indices and put $u := \{1, \dots, n\} \setminus v$; let $U \in \mathbb{R}^{n \times (n-k)}$ and $V \in \mathbb{R}^{n \times k}$ consist of the columns of $I_n$ with indices in $u$ and $v$, so that $UU^{\mathsf{T}} + VV^{\mathsf{T}} = I_n$. Interval arithmetic, boxes and interiors are as on [Verified inclusions for linear systems and matrix nonsingularity](verified-inclusions-for-linear-systems.md), extended entrywise to $n \times k$ matrices. Define the interval matrix

$$
f(\mathbf{X}) := -R\bigl(A\tilde{X} - \tilde{\lambda}\tilde{X}\bigr) + \Bigl\{I_n - R\bigl((A - \tilde{\lambda} I_n)UU^{\mathsf{T}} - (\tilde{X} + UU^{\mathsf{T}}\mathbf{X})V^{\mathsf{T}}\bigr)\Bigr\}\mathbf{X},
$$

evaluated in interval arithmetic.

**Theorem (Rump, Theorem 13.9).** If $f(\mathbf{X}) \subseteq \operatorname{int} \mathbf{X}$, then there are real matrices $\hat{M} \in \mathbb{R}^{k \times k}$ and $\hat{Y} \in \mathbb{R}^{n \times k}$ with

$$
\hat{M} \in \tilde{\lambda} I_k + V^{\mathsf{T}}\mathbf{X}, \qquad \hat{Y} \in \tilde{X} + UU^{\mathsf{T}}\mathbf{X}, \qquad A\hat{Y} = \hat{Y}\hat{M},
$$

such that $\hat{Y}$ has rank $k$, so its columns form a basis of a $k$-dimensional [invariant subspace](../../../LinearAlgebra/linear-maps-and-duality/invariant-subspace.md) of $A$, and the [Jordan canonical form](../../../LinearAlgebra/eigenvalues-and-canonical-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md) of $\hat{M}$ over $\mathbb{C}$ coincides, up to the order of the blocks, with a $k \times k$ principal submatrix of the Jordan canonical form of $A$ over $\mathbb{C}$ (both matrices being regarded as complex matrices). Moreover $R$ and every real matrix in the interval matrix $(A - \tilde{\lambda} I_n)UU^{\mathsf{T}} - (\tilde{X} + UU^{\mathsf{T}}\mathbf{X})V^{\mathsf{T}}$ are nonsingular.

For $k = 1$ this is an inclusion of a real eigenvalue $\hat{M} \in \tilde{\lambda} + V^{\mathsf{T}}\mathbf{X}$ and an eigenvector normalized by one frozen component; for larger $k$ the eigenvalues of $\hat{M}$ are $k$ eigenvalues of $A$, counted with algebraic multiplicity, and they need not be distinct.

## Depends on

- [Interval arithmetic operations](../../numerical-analysis/interval-arithmetic/interval-arithmetic-operations.md)
- [Verified inclusions for linear systems and matrix nonsingularity](verified-inclusions-for-linear-systems.md)
- [T-invariant subspace of a linear operator T on a vector space V, and the restriction T_W](../../../LinearAlgebra/linear-maps-and-duality/invariant-subspace.md)
- [Jordan normal form](../../../LinearAlgebra/eigenvalues-and-canonical-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md)

## Proof depends on

- [Brouwer's fixed-point theorem for the standard simplex](../../../Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/exists-fixed-point.md)
- [Verified inclusions for linear systems and matrix nonsingularity](verified-inclusions-for-linear-systems.md)
- [Interval evaluation encloses the range](../../numerical-analysis/interval-arithmetic/interval-evaluation-encloses-the-range.md)

## Sources

- S. M. Rump, *Verification methods: Rigorous results using floating-point arithmetic*, Acta Numerica 19 (2010), 287–449, Section 13.4, (13.41)–(13.45), Figure 13.2, Theorem 13.9 with its proof and the remarks following it on the cases $k = 1$ and $k = n$, [DOI:10.1017/S096249291000005X](https://doi.org/10.1017/S096249291000005X). The source states the theorem over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$; this page states the real case. Section, theorem and equation numbers follow the author's corrected copy of the article.
