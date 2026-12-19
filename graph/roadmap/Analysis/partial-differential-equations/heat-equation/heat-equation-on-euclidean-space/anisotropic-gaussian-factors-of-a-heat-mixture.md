# Anisotropic Gaussian factors of a heat mixture

Let the observed probability measure on $\mathbb R^d$ be a finite positive mixture

$$\mu=\sum_{j=1}^m p_j N(b_j,C_j),\qquad p_j>0,\quad\sum_jp_j=1.$$

The centers are arbitrary. Each covariance $C_j$ is a real symmetric positive semidefinite matrix; a Gaussian is allowed to live on an affine subspace or at one point. A **removable covariance** is a real symmetric $S\succeq0$ such that $\mu=N(0,S)*\nu$ for some probability measure $\nu$, not assumed to be a mixture. The order $A\preceq B$ means that $B-A$ is positive semidefinite. A heat evolution of duration $t$ with constant diffusion tensor $D$ adds covariance $2tD$, not $tD$.

Exactly the common positive semidefinite lower bounds of the $C_j$ are removable. For each such $S$ the unique earlier measure is

$$\nu=\sum_j p_jN(b_j,C_j-S).$$

The feasible set can also be read from $\mu$ without first identifying the components. In every real direction $u$ define its directional envelope by

$$q(u)=-2\limsup_{r\to+\infty}r^{-2}\log|\widehat\mu(ru)|,\qquad \widehat\mu(\xi)=\int e^{i\xi\cdot x}\,d\mu(x),$$

with $\log0=-\infty$. Then $q(u)=\min_j u^TC_j u$, and $S\succeq0$ is removable if and only if $u^TSu\le q(u)$ for every $u$. The envelope need not itself be a quadratic form. In contrast with scalar backward time, there need not be a **greatest** removable covariance. Below we characterize all maximal ones, give a unique determinant maximizer for two positive definite components, and describe the entire maximal set for two planar components, distinguishing singular input covariances from singular maximal factors.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md): the standard heat kernel at time $t>0$ is the density of $N(0,2tI)$. Applying a linear map $D^{1/2}$ to that Gaussian gives the constant-tensor kernel with covariance $2tD$; for singular $D$ this is interpreted as a measure. Equivalently $N(b,C)$ is the law of $b+C^{1/2}Z$ for a standard Gaussian vector $Z$. This definition includes singular covariances, and integrating the one-dimensional Gaussian along a linear functional yields its characteristic function $e^{i\xi\cdot b-\xi^TC\xi/2}$.

## Proof depends on

- [Hadamard's determinant inequality](../../../../LinearAlgebra/positive-definite-matrices/hadamard-s-inequality-and-determinant-bounds-for/hadamard-s-determinant-inequality/hadamard-determinant-inequality.md): first establish the envelope, before using matrix optimization. Fix $u$, set $a=\min_j u^TC_j u$ and factor $e^{-ar^2/2}$ from $\widehat\mu(ru)$. The remaining sum is $F(r)+o(1)$, where $F(r)$ contains precisely the terms on the minimal quadratic level. Group equal projected centers on that level: $F(r)=\sum_l w_l e^{ir\omega_l}$ with distinct real $\omega_l$ and strictly positive $w_l$. The whole factored sum has modulus at most one. It cannot have extra Gaussian decay even if $F$ has infinitely many zeros. Indeed its leading part satisfies

$$\lim_{R\to\infty}\frac1R\int_0^R |F(r)|^2dr=\sum_l w_l^2>0,$$

since the averages of $e^{ir(\omega_l-\omega_k)}$ vanish for $k\ne l$. Hence some sequence $r\to\infty$ has $|F(r)|$ bounded below by a positive constant, and so does the full factored sum on a tail of that sequence. The upper bound and this subsequence give exactly the specified limsup, including the case $a=0$. For the two-component mixture with weights $1/2$, equal covariance $C$ and centers $\pm b$, one has $\widehat\mu(ru)=e^{-r^2u^TCu/2}\cos(r u\cdot b)$. If $u\cdot b\ne0$, arbitrarily large cosine zeros and arbitrarily large points of modulus one show why an ordinary limit need not exist.

If $S$ is removable, $|\widehat\mu(ru)|\le e^{-r^2 u^TSu/2}$ since $|\widehat\nu|\le1$. The envelope gives necessity of every matrix inequality. Conversely when $S\preceq C_j$ for all $j$, Gaussian convolution adds covariances, so the stated remainder works, even when some residual covariance is singular. For uniqueness, division by the nowhere-zero Gaussian characteristic function fixes $\widehat\nu$. Characteristic functions determine finite measures: one may multiply by an isotropic Gaussian transform, invert the resulting integrable transform, and send that Gaussian variance down to zero by weak convergence. This argument also proves that different positive finite-mixture descriptions cannot change the removable set.

**Maximality.** A feasible $S$ is maximal in this order precisely when

$$\bigcap_{j=1}^m \operatorname{ran}(C_j-S)=\{0\}.$$

In fact a nonzero positive increment $E$ allowed by every slack $C_j-S$ must have range in every slack range: its kernel contains each slack kernel by positivity. Conversely if a unit vector $v$ belongs to every slack range, each slack dominates a positive multiple of $vv^T$. To see it, restrict to that slack's range where its smallest eigenvalue is positive and use the projection onto this range. There are finitely many slacks, so taking the least such multiple supplies a common nonzero increment. A maximal matrix cannot be enlarged; a greatest matrix would additionally dominate *every* feasible matrix.

**Largest determinant for two positive definite covariances.** Make an invertible congruence that sends $C_1$ to $I$ and then $C_2$ to $D=\operatorname{diag}(d_1,\ldots,d_d)$: whiten by $C_1^{-1/2}$ and diagonalize the resulting symmetric matrix orthogonally. This is an order isomorphism and multiplies all candidate determinants by the same positive constant. For a feasible transformed $X$, $X_{ii}\le \min(1,d_i)$. Hadamard's determinant inequality applied to the rows of $X^{1/2}$ yields

$$\det X\le\prod_i X_{ii}\le\prod_i\min(1,d_i).$$

The diagonal matrix with these clipped entries achieves equality. The bound is positive, so any maximizer is positive definite and all rows of its square root are nonzero. Equality in Hadamard here forces mutually orthogonal rows: Gram–Schmidt gives the determinant as the product of successive projection lengths onto the preceding rows' orthogonal complements, each at most the original length, with equality precisely when that projection makes no change. Consequently $X$ is diagonal and each of its entries must attain its individual bound. This proves uniqueness, independently of the diagonalizing basis. Undo the congruence to get the maximum-volume factor in the original coordinates. No volume is assigned to a non-full-dimensional covariance ellipsoid by this determinant objective.

**All maximal planar factors.** For two comparable covariances the smaller one is greatest. If at least one covariance is singular, let $L=\operatorname{ran}C_1\cap\operatorname{ran}C_2$. Every feasible $X$ has range in $L$. If $L=0$ the only choice is zero. Otherwise $L$ is a line with unit vector $e$, and every candidate is $X=t ee^T$, $t\ge0$. In an orthonormal basis beginning with $e$, write $C_j=\left(\begin{smallmatrix}u_j&v_j\\v_j&w_j\end{smallmatrix}\right)$. The two-by-two positivity test gives $t\le t_j=u_j-v_j^2/w_j$ when $w_j>0$, and $t\le t_j=u_j$ when $w_j=0$ (then $v_j=0$). Thus $\min(t_1,t_2)ee^T$ is greatest. Now suppose both inputs are positive definite and incomparable. The two whitened eigenvalues can be ordered $0<a<1<b$ and the constraints are $0\preceq X\preceq I,\operatorname{diag}(a,b)$. Put $A=1-a$ and $B=b-1$. Every maximal $X$, and only such an $X$, has the form

$$X_{k,\pm}=\begin{pmatrix}a-Ak&\pm\sqrt{ABk(1+k)}\\\pm\sqrt{ABk(1+k)}&1-Bk\end{pmatrix},\qquad 0\le k\le\frac{a}{b-a},$$

where the off-diagonal signs are the same and coincide at $k=0$. To verify completeness, neither slack can vanish because the bounds are incomparable. A full-rank slack would have nonzero range intersection with the other nonzero slack. Thus both must have rank one at a maximal point. Write the diagonal entries as $a-u,1-v$ with $u,v\ge0$, and let the off-diagonal be $w$. Vanishing of the two slack determinants gives $(A+u)v=w^2=u(B+v)$, so $Av=Bu$, i.e. $u=Ak,v=Bk$. The displayed off-diagonal follows. The candidate determinant is $a-(b-a)k$. Nonnegativity therefore requires the stated interval, on which both diagonal entries stay positive (at the upper endpoint they equal $a(b-1)/(b-a)$ and $b(1-a)/(b-a)$). The two slacks have nonnegative diagonals, determinant zero and positive rank, so are positive semidefinite. Their lines of range are distinct: their difference is $I-\operatorname{diag}(a,b)$, of full rank. The maximality test gives sufficiency. At $k=0$ lies the determinant maximizer; at $k=a/(b-a)$ there are two distinct singular rank-one endpoints. Since two distinct maximal elements cannot both lie below a single feasible greatest element, there is no greatest removable covariance in this case.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=121), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.4, (3.2.18)–(3.2.24), printed p. 111, for the isotropic multidimensional heat equation and product Gaussian kernel. The matrix covariance interpretation, Fourier envelope, factor and remainder tests and maximality and determinant statements are deductions here.
