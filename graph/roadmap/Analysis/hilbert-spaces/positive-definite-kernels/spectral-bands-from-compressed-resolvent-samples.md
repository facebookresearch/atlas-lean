# Spectral bands from compressed resolvent samples

Given distinct upper-half-plane nodes $z_1,\ldots,z_m$ ($m\ge1$) and bounded operators $R_1,\ldots,R_m$ on a nonzero complex Hilbert space $E$, seek a **single** isometry $V:E\to\mathcal H$ and bounded self-adjoint $A$ with $R_j=V^*(A-z_jI)^{-1}V$ for every $j$. The samples need not commute. Inner products are linear in the second entry. Which real intervals can contain the entire spectrum of such an $A$?

Let $R=[R_1\ \cdots\ R_m]:E^m\to E$. Form the following block operators, using the identity on $E$ in **every** block where $I_E$ appears in $N$:

$$K_{ij}=\frac{R_j-R_i^*}{z_j-\bar z_i},\qquad M=\begin{pmatrix}I_E&R\\ R^*&K\end{pmatrix},$$

$$N(c)_{ij}=I_E+(z_j-c)R_j+(\bar z_i-c)R_i^*+(\bar z_i-c)(z_j-c)K_{ij}.$$

For $c\in\mathbb R$ and $r\ge0$, the necessary and sufficient joint test for $\sigma(A)\subset[c-r,c+r]$ is

$$ M\succeq0,\qquad N(c)\preceq r^2K.$$

In particular the cross blocks, not just the individual diagonal-node inequalities, are required. The test does not use $K^{-1}$. For any feasible band, the least Hilbert dimension of $\mathcal H\ominus VE$ is exactly $\dim\overline{\operatorname{ran}(K-R^*R)^{1/2}}$. When $E$ is finite-dimensional, the least **ambient** dimension is $\operatorname{rank}M$.

**Shortest band.** Reject if $M$ is not positive or if $N(0)\le C K$ holds for no finite $C\ge0$. Otherwise every center $c$ has a least possible radius, attained on the canonical space $\mathcal H_0$ defined below, with

$$r_*(c)^2=\sup_{\langle u,Ku\rangle>0}\frac{\langle u,N(c)u\rangle}{\langle u,Ku\rangle}.$$

There is a unique center $c_*$ minimizing this one-variable function, and $r_*(c)^2\ge r_*(c_*)^2+(c-c_*)^2$. Thus minimizing the displayed quotient supremum gives the sharp enclosing interval.

**Completions and forcing.** Let $\mathcal H_0$ be the Hilbert space obtained from $E\oplus E^m$ with the nonnegative form $\langle x,My\rangle$ by dividing out its null vectors and completing. Let $V$ and $Y_1,\ldots,Y_m$ be the maps induced by the inclusions of $E$ as the first and the $(j+1)$-st summand, $Yu=\sum_jY_ju_j$ for $u\in E^m$, $\mathcal D=\overline{\{Yu:u\in E^m\}}$ and $\mathcal F=\mathcal H_0\ominus\mathcal D$. Fix a feasible band $[c-r,c+r]$. If $r=0$, the only realization on any space is $A=cI$. If $r>0$, the map $Yu\mapsto r^{-1}\sum_j(V+(z_j-c)Y_j)u_j$ extends to a contraction $\mathcal D\to\mathcal H_0$. Write $B:\mathcal D\to\mathcal D$ and $Q:\mathcal D\to\mathcal F$ for its components, so that $B$ is self-adjoint, and let $\Gamma:\mathcal D\to\mathcal F$ be the contraction with $\Gamma(I-B^2)^{1/2}=Q$ that vanishes on the kernel of $(I-B^2)^{1/2}$. The self-adjoint $A$ on $\mathcal H_0$ with $(A-z_jI)^{-1}V=Y_j$ for every $j$ and $\sigma(A)\subset[c-r,c+r]$ are exactly

$$A=cI+r\begin{pmatrix}B&Q^*\\ Q&Z\end{pmatrix},\qquad -I_{\mathcal F}+\Gamma(I-B)\Gamma^*\le Z\le I_{\mathcal F}-\Gamma(I+B)\Gamma^*,$$

with $Z$ self-adjoint on $\mathcal F$, and this operator interval is not empty. The samples determine the whole function $z\mapsto V^*(A-zI)^{-1}V$ on the upper half-plane, among **all** realizations with spectrum in the band on any Hilbert space, even larger ones, if and only if $r=0$ or $\Gamma\Gamma^*=I_{\mathcal F}$.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the resolvent of a bounded self-adjoint operator at nonreal $z$, and $\sigma(A)\subset[c-r,c+r]$ exactly when $\|A-cI\|\le r$.

## Proof depends on

- [Ordered first resolvent identity](../../operator-algebras/banach-algebras-and-functional-calculus/riesz-integral/resolvent-mul-resolvent.md): the Gram blocks $K_{ij}$ of the resolvent columns.
- [Cauchy–Schwarz inequality in an inner product space](../inner-product-spaces-and-their-completions/cauchy-schwarz.md): null vectors of the nonnegative form defining $\mathcal H_0$.
- [Douglas' lemma: majorization gives a norm-bounded factor](../../operator-theory/bounded-operators/douglas-factorization-lemma/exists-factorization-of-majorization.md): the contraction $\Gamma$.

## Expansion

- The quotient of a space with a nonnegative Hermitian form by its null vectors, and the completion of the resulting inner product space to a Hilbert space.
- Positivity of a two-by-two operator block with a factored off-diagonal block, by completing the square.
- Resolvents of a bounded self-adjoint operator as norm limits of polynomials in it, and reducing subspaces of cyclic spans.
- The identity theorem for power series, applied to the expansion of the resolvent at infinity.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=97), AMS Graduate Studies in Mathematics 157 (2014), §2.4, (2.84), printed p. 85, for the first resolvent identity; §3.1, (3.42)–(3.43), printed p. 107, for the scalar spectral integral of a resolvent and its imaginary part. Proving Cauchy–Schwarz for a nonnegative sesquilinear form is posed as an exercise in Problem 0.24, (0.56), printed p. 26. The main result is derived here.
