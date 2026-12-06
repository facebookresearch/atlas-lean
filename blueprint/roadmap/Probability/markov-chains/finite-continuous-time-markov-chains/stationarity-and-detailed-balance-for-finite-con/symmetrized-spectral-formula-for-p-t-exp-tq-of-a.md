# Spectral formula for a reversible rate matrix

Let $Q=(q_{ij})$ be a real [rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md) on a finite nonempty set: $q_{ij}\ge 0$ for $i\ne j$ and $\sum_j q_{ij}=0$ for every $i$. Let $\pi$ be a strictly positive probability vector in [detailed balance](is-detailed-balance.md) with $Q$. Write $D=\operatorname{diag}(\pi_i)$ and $H=D^{1/2}=\operatorname{diag}(\sqrt{\pi_i})$. Then $S=HQH^{-1}$ is real symmetric. There are a real orthogonal matrix $U$ and a real diagonal matrix $\Lambda=\operatorname{diag}(\lambda_k)$ with $S=U\Lambda U^\top$. All the $\lambda_k$ are nonpositive, and the [transition function](../the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md) is

$$P(t)=e^{tQ}=H^{-1}U\operatorname{diag}(e^{t\lambda_k})U^\top H\qquad(t\ge 0).$$

No irreducibility is assumed; the zero eigenvalue need not be simple. For four states with every off-diagonal rate equal to $\alpha\ge 0$, the diagonal entries of $P(t)$ are $(1+3e^{-4\alpha t})/4$ and the off-diagonal entries are $(1-e^{-4\alpha t})/4$.

## Depends on

- [Rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Detailed balance](is-detailed-balance.md)
- [Finite transition function](../the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)

## Proof depends on

- [Detailed balance implies invariance for the generator](vec-mul-eq-zero.md)
- [The form of a reversible generator](../../dirichlet-forms/form-eq-neg-sum-mul-mul-vec.md): take both arguments equal and the killing rate zero.
- [Simultaneous diagonalization by congruence](../../../../LinearAlgebra/bilinear-and-quadratic-forms/simultaneous-diagonalization-by-congruence/simultaneous-diagonalization-pos-def.md): take the positive definite matrix to be the identity.
- [Intertwining passes to the exponential](../../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/exp-mul-eq-mul-exp-of-mul-eq.md)

## Proof

**Symmetry and eigenvectors.** Positivity makes $H$ invertible. Row $i$ is multiplied by $\sqrt{\pi_i}$ and column $j$ by $1/\sqrt{\pi_j}$, so detailed balance gives

$$S_{ij}=\frac{\pi_i q_{ij}}{\sqrt{\pi_i}\sqrt{\pi_j}}=\frac{\pi_j q_{ji}}{\sqrt{\pi_i}\sqrt{\pi_j}}=S_{ji}.$$

Multiplying all weights by the same positive constant scales $H$ by a scalar and $H^{-1}$ by its reciprocal; thus positive balancing weights may first be normalized without changing either conjugation.

It is $S$, not necessarily $Q$, to which the real spectral theorem applies. In the congruence theorem with the second matrix $I$, the diagonalizer $U$ satisfies $U^\top I U=I$ and $U^\top S U=\Lambda$. Thus its columns $u_k$ form an orthonormal eigenbasis of $S$. Since $QH^{-1}=H^{-1}S$, the vectors $H^{-1}u_k$ form an eigenbasis of $Q$ with the same eigenvalues, including multiplicities.

**Sign of the spectrum.** Put $w_{ij}=\pi_i q_{ij}$. The row sums of $w$ vanish, and so do its column sums: for fixed $j$, detailed balance gives $\sum_i w_{ij}=\pi_j\sum_i q_{ji}=0$. These are the weighted stationarity equations $\pi Q=0$. For any real $v$ write $v=Hz$. Then $v^\top S v=z^\top DQz=\sum_{i,j} w_{ij}z_i z_j$. In the expansion of $\sum_{i,j}w_{ij}(z_i-z_j)^2$, the $z_i^2$ terms sum to zero by the row sums and the $z_j^2$ terms by the column sums. Hence

$$v^\top S v=-\tfrac12\sum_{i,j}\pi_i q_{ij}(z_i-z_j)^2\le 0.$$

The factor $1/2$ is for the sum over ordered pairs. The diagonal terms vanish because $z_i-z_i=0$; only the **off-diagonal** rates need be nonnegative. Substitution of $v=u_k$ gives $\lambda_k\lVert u_k\rVert^2\le 0$. Also $Q\mathbf 1=0$ by the row sums, so $H\mathbf 1$ is a zero eigenvector of $S$; this does not imply it spans the kernel.

**Exponentiating the intertwining.** Set $X=H^{-1}U$. The eigenvector equations give $QX=X\Lambda$, hence $Q^m X=X\Lambda^m$ by induction, starting at $m=0$. Multiply by $t^m/m!$ and sum. In a submultiplicative operator norm the matrix exponential series for $tA$ is absolutely convergent, bounded term by term in norm by $(|t|\lVert A\rVert)^m/m!$. Multiplication by the fixed matrix $X$ therefore passes through the sum, giving $e^{tQ}X=Xe^{t\Lambda}$. Since $\Lambda$ is diagonal, the scalar series exponentiates each diagonal entry. Multiplying on the right by $X^{-1}=U^\top H$ proves the formula. In particular,

$$P_{ij}(t)=\sqrt{\pi_j/\pi_i}\sum_k U_{ik}e^{t\lambda_k}U_{jk}.$$

At $t=0$ all the exponential factors are $1$, so $P(0)=H^{-1}UU^\top H=I$.

## Examples

**Four labels with equal jump rates.** There are three possible jumps in each row, each at rate $\alpha$, so $q_{ii}=-3\alpha$. Take uniform weights and let $C=\mathbf 1\mathbf 1^\top/4$ be the orthogonal projection onto the constants. Then $K=I-C$ projects onto their orthogonal complement and $Q=-4\alpha K$. Thus $Q$ is zero on the constants and acts by $-4\alpha$ on the three-dimensional complement. Exponentiating on the two subspaces gives $P(t)=C+e^{-4\alpha t}K$. Reading its entries gives the two stated formulas. At $\alpha=0$ the two eigenvalues coincide at zero, with total multiplicity four; then $P(t)=I$ for every $t$. At $t=0$ the same identity holds for every $\alpha$. This is also the [equal-input transition formula](../the-sticky-equal-input-kernel-on-a-finite-state/ctmc-transition-equal-input-rate.md) with uniform weights and total scaling $4\alpha$.

**Unequal weights detect a reversed conjugation.** Take $\pi=(4/5,1/5)$ and $Q=\begin{pmatrix}-1&1\\4&-4\end{pmatrix}$. Both balance fluxes are $4/5$, and $H$ is proportional to $\operatorname{diag}(2,1)$. Hence $S=\begin{pmatrix}-1&2\\2&-4\end{pmatrix}$. Independently, $Q^2=-5Q$, so the series gives $P(t)=I+(1-e^{-5t})Q/5$. In particular $P_{12}=(1-e^{-5t})/5$ and $P_{21}=4(1-e^{-5t})/5$, as in the [two-state formula](../the-sticky-equal-input-kernel-on-a-finite-state/ctmc-transition-two-state-rate.md). Since $e^{tS}$ is symmetric, swapping $H^{-1}$ and $H$ gives the transpose of the correct answer: the two entries are exchanged and differ for every $t>0$.

**A reducible generator with nonzero jumps.** With uniform weights on three states take

$$Q=\begin{pmatrix}-1&1&0\\1&-1&0\\0&0&0\end{pmatrix}.$$

Here $S=Q$. The vectors $(1,1,0)^\top$ and $(0,0,1)^\top$ are independent zero modes, while $(1,-1,0)^\top$ has eigenvalue $-2$. The exponential fixes the first two vectors and multiplies the third by $e^{-2t}$.

## Background

- [GTR rate matrices](../../../../Biology/phylogenetics/substitution-models/time-reversible-nucleotide-substitution-models/is-rate-matrix-gtr-rate.md)

## Expansion

For a source comparison of the full reversible formula, match the row-generator convention and strictly positive weights, the order of the two diagonal factors, and the nonpositive spectrum allowing repeated zero modes to precise passages in the literature. The exponential intertwining identity alone does not address detailed balance or the sign of the spectrum.

## Sources

- [`Stationary.lean`](https://github.com/facebookresearch/atlas-lean/blob/435e879ccf70adff2b7252487240b647c74a54af/MathlibExt/Probability/Process/ContinuousTimeMarkovChain/Stationary.lean), `IsDetailedBalance.vecMul_eq_zero`, gives the weighted column sums. [`Finite.lean`](https://github.com/facebookresearch/atlas-lean/blob/435e879ccf70adff2b7252487240b647c74a54af/MathlibExt/Probability/DirichletForm/Finite.lean), `form_eq_neg_sum_mul_mulVec`, gives the generator form; its killing term is zero here because the row sums vanish.
- [`SimultaneousDiagonalization.lean`](https://github.com/facebookresearch/atlas-lean/blob/435e879ccf70adff2b7252487240b647c74a54af/MathlibExt/LinearAlgebra/Matrix/SimultaneousDiagonalization.lean), `simultaneous_diagonalization_posDef`, with $P=I$, gives real orthogonal diagonalization. [`MatrixExponentialIntertwining.lean`](https://github.com/facebookresearch/atlas-lean/blob/435e879ccf70adff2b7252487240b647c74a54af/MathlibExt/Analysis/Normed/Algebra/MatrixExponentialIntertwining.lean), `Matrix.exp_mul_eq_mul_exp_of_mul_eq`, gives $AX=XB\Rightarrow e^AX=Xe^B$; here $A=tQ$, $B=t\Lambda$ and $X=H^{-1}U$.
- C. Moler and C. Van Loan, “Nineteen dubious ways to compute the exponential of a matrix, twenty-five years later”, *SIAM Review* 45 (2003), 3–49. Further reading on eigenvector methods for the matrix exponential, not a source for detailed balance.
