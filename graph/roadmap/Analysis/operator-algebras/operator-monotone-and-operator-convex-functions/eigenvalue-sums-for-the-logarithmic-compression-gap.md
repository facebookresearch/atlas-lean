# Eigenvalue sums for the logarithmic compression gap

Let $A$ be a bounded self-adjoint operator on a complex Hilbert space $H$ with $mI\le A\le MI$, $0<m<M<\infty$. For a closed subspace $S$ write $J:S\to H$ for the inclusion, $P=JJ^*$, $B=J^*AJ$ and $V=(I-P)AJ:S\to S^\perp$. Define the logarithmic compression gap by

$$
 D=\log B-J^*(\log A)J.
$$

Then $D\ge0$, and $\ker D$ is the largest closed $B$-invariant subspace contained in $\ker V$. In particular $D=0$ exactly when $A$ leaves $S$ invariant. A rank-one $V$ need not give a finite-rank $D$.

If $V$ is compact, so is $D$. For every positive integer $k\le\dim S$, with the latter restriction vacuous in infinite dimension, one has

$$
 \frac{1}{2M^2}\sum_{i=1}^k s_i(V)^2\ \le\ \sum_{i=1}^k\lambda_i(D)\ \le\ \frac{1}{2m^2}\sum_{i=1}^k s_i(V)^2.
$$

Here the eigenvalues of $D$ and the singular values of $V$ are ordered from largest to smallest, repeated by multiplicity and padded with zeros if necessary. Both constants are optimal for each $k$ and each fixed pair $m<M$. This is a comparison of eigenvalue sums, not a two-sided operator-order bound by $V^*V$.

## Depends on

- [Compression of an operator to a subspace](../../operator-theory/eigenvalue-inequalities/cauchy-interlacing-theorem/compression.md): $B$ is the compression to $S$; $V$ is the remaining component on applying $A$ to that same input. With respect to $S\oplus S^\perp$, the blocks of $A$ are $B,V^*,V,C$ with $C$ the compression to $S^\perp$. Both compressions have bounds $mI,MI$.
- [Spectral integration against a projection-valued measure](../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md): use the real natural logarithm on $[m,M]$ in the bounded spectral calculus. For compact $V$ the squared singular values are precisely the eigenvalues of $W=V^*V$.

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): for $x\in[m,M]$ integrate $(1+t)^{-1}-(x+t)^{-1}$ from $0$ to $R$. The result is $\log x+\log((1+R)/(x+R))$, converging uniformly to $\log x$. Applying the bounded spectral calculus and subtracting the compressed identity gives $D=\int_0^\infty [J^*(A+tI)^{-1}J-(B+tI)^{-1}]dt$ in operator norm, without commuting $A$ with the projection.
- [Schur complement of an invertible block](../../../LinearAlgebra/matrix-decompositions/block-elimination-by-schur-complements/schur.md): put $R_t=(B+tI)^{-1}$ and $Q_t=C+tI-VR_tV^*$. The block elimination works on Hilbert spaces: for $z\in S^\perp$, minimizing the quadratic form of $A+tI$ at $(y,z)$ over $y\in S$ gives $\langle z,Q_t z\rangle$, by completing the square around $y=-R_tV^*z$. Each such value before minimization is at least $(m+t)\|z\|^2$, and taking $y=0$ gives the upper bound $(M+t)\|z\|^2$. Hence $Q_t$ is invertible. Solving $(A+tI)(y,z)=(x,0)$ first for $y=R_t(x-V^*z)$ and then for $z=-Q_t^{-1}VR_t x$ gives

$$
 D=\int_0^\infty R_t V^*Q_t^{-1}V R_t\,dt.
$$

The integrand is positive, norm continuous in $t$, and bounded by $\|V\|^2/(m+t)^3$, so the integral is absolutely norm convergent. If $V$ is compact, $VR_t$ maps bounded sets into relatively compact sets, and the bounded operator $R_tV^*Q_t^{-1}$ preserves relative compactness. Thus the integrand is compact on $S$. By [Compact operators as a closed star ideal](../../not-yet-classified/calkin/compact-endomorphism-closed-star-ideal.md), its finite Riemann sums and their operator-norm limits are compact. The norm-small tail then gives compactness of $D$. For any $x$, its form value is the integral of $\|Q_t^{-1/2}VR_t x\|^2$. By continuity and positivity, $x\in\ker D$ if and only if $VR_t x=0$ for every $t\ge0$.
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/bounded-linear-operator.md): expand $R_t=t^{-1}\sum_{j\ge0}(-B/t)^j$ in operator norm for $t>\|B\|$. If $VR_t x$ vanishes there, each $VB^j x$ is zero: successively remove vanishing lower powers, multiply by $t^{j+1}$ and let $t\to\infty$, using the geometric remainder. Thus the closed span of the vectors $B^j x$ for $j\ge0$ is $B$-invariant and annihilated by $V$. Conversely any closed $B$-invariant subspace $N$ is reducing since $B$ is self-adjoint. The inverse of $B+tI$ preserves $N$: its restriction to $N$ is self-adjoint and bounded below by $m+t$, hence has closed dense range in $N$. If $N\subseteq\ker V$ then $VR_t x=0$ for every $x\in N$. Together these arguments identify $\ker D=\bigcap_{j\ge0}\ker(VB^j)$, which is itself closed and invariant, and give the equality case for $D=0$.

For the rank example, take $S=\ell^2(\mathbb N_{\ge1})$, $S^\perp=\mathbb C$, $Be_j=(2+1/j)e_j$, $C=2$, $g=(2^{-j})_{j\ge1}$ and $Vx=\langle g,x\rangle$. The block operator has spectrum in $[1,4]$ since $2I\le B\oplus C\le3I$ and the off-diagonal block operator has norm $\|V\|=\|g\|<1$. The kernel description gives $(\ker D)^\perp=\overline{\operatorname{span}}\{B^jg:j\ge0\}$. Its dimension is infinite, since a polynomial annihilating $g$ under $B$ must vanish at every distinct $2+1/j$. For self-adjoint $D$ the closure of its range is $(\ker D)^\perp$, proving the example.
- [Spectral theorem for compact normal operators](../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md): now assume $V$ compact. For a positive compact $Z$ write $F_k(Z)$ for its leading $k$-eigenvalue sum. This is the supremum of $\sum_{j=1}^k\langle x_j,Zx_j\rangle$ over orthonormal $k$-tuples in $S$. Indeed in an eigenbasis the coefficients on the eigenvalues are $\sum_j|\langle x_j,e_i\rangle|^2\le1$ of total mass at most $k$; such weights give at most the sum of the largest $k$ eigenvalues (moving mass to larger entries can only increase the sum). Choosing the leading eigenvectors, padded from the kernel when necessary, attains the bound. The same weight argument applies whenever the coefficients separately lie in $[0,1]$ and have total at most $k$.

For the upper bound, fix any orthonormal tuple $x_j$. Since $Q_t^{-1}\le I/(m+t)$, the sum of the integrand’s form values on this tuple is at most $(m+t)^{-1}\sum_j\langle R_tx_j,W R_tx_j\rangle$. In an eigenbasis $e_i$ of $W$, the weights $\sum_j|\langle x_j,R_t e_i\rangle|^2$ are each at most $\|R_t\|^2$ and sum to at most $k\|R_t\|^2$ by Parseval. As $\|R_t\|\le1/(m+t)$, the sum is at most $F_k(W)/(m+t)^3$ after including the factor from $Q_t^{-1}$. Integrate and take the supremum over tuples.

For the lower bound use a **single fixed tuple**, the top $k$ eigenvectors $e_1,\ldots,e_k$ of $W$, with eigenvalues $w_i$. Since $Q_t^{-1}\ge I/(M+t)$, its form sum for the integrand is at least $(M+t)^{-1}\sum_{j=1}^k\sum_i w_i|\langle e_i,R_t e_j\rangle|^2$. Keep just $i=j$ for $1\le j\le k$. Each diagonal factor $\langle e_j,R_t e_j\rangle$ is at least $1/(M+t)$, giving $F_k(W)/(M+t)^3$. Integrate on this tuple and use the variational description for $D$. The two constants now follow from $\int_0^\infty(a+t)^{-3}dt=1/(2a^2)$.

To see sharpness take a two-dimensional block with both diagonal entries $d$ and off-diagonal entries $\epsilon>0$, and compress to its first coordinate. Its eigenvalues are $d\pm\epsilon$, $V^*V=\epsilon^2$, and the logarithmic gap is $-\tfrac12\log(1-\epsilon^2/d^2)$, since the two unit eigenvectors have equal squared first coordinate. For $d=m+\epsilon$ or $d=M-\epsilon$, with $2\epsilon<M-m$, the block meets the specified bounds. As $\epsilon\downarrow0$ the ratio of the gap to $\epsilon^2$ tends to $1/(2m^2)$ or $1/(2M^2)$ respectively. Taking $k$ identical orthogonal blocks and one compressed coordinate from each gives the same sharp ratios for every $k$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=114), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.1, (3.19)–(3.21), printed pp. 102–103, for the bounded spectral calculus and its norm continuity in the multiplier. The compressed logarithm identity, both sharp eigenvalue-sum estimates and the kernel and rank conclusions are deductions here.
