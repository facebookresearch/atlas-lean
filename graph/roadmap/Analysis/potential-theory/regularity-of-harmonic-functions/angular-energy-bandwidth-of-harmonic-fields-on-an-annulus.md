# Angular energy bandwidth of harmonic fields on an annulus

Let $u=(u_1,\ldots,u_d)$ have $d\ge1$ real, single-valued harmonic components on $A=\{r_0<|z|<r_1\}$, where $0<r_0<r_1<\infty$. Write its complex gradient and its pointwise Dirichlet energy density (without a factor of one half) as

$$W(z)=u_x(z)-i u_y(z)=\sum_{n\in\mathbb Z}a_nz^n,\qquad E(z)=|u_x(z)|^2+|u_y(z)|^2=\|W(z)\|_{\mathbb C^d}^2.$$

Here $a_n\in\mathbb C^d$ are the Laurent coefficients of $W$ on $A$, and $\langle v,w\rangle_{\mathbb C^d}=\sum_{l=1}^d\overline{v_l}\,w_l$ is the inner product of $\mathbb C^d$, conjugate-linear in its first variable, with norm $\|\cdot\|_{\mathbb C^d}$.

Fix an integer $m\ge0$. Suppose $E(re^{i\theta})$, as a function of $\theta$, has no Fourier modes of index $|k|>m$ for radii in a set having an accumulation point **inside** $(r_0,r_1)$. This is a condition on the angular variation of the density, not just on the mean energy of each circle. It is equivalent to

$$\langle a_n,a_j\rangle_{\mathbb C^d}=0\qquad\text{whenever }|j-n|>m.$$

Consequently the same bandwidth bound holds on every circle in the annulus. The Laurent support $S=\{n:a_n\ne0\}$ is finite: it fits in at most $d$ integer intervals of the form $\{h,h+1,\ldots,h+m\}$. Conversely **every subset** of such a union occurs, even with independently prescribed positive norms of its nonzero coefficient vectors. Thus the maximum possible size is exactly $d(m+1)$. The locations of the intervals need not be close to zero or to each other. This support criterion describes which sets occur; for already prescribed coefficient vectors, their mutual orthogonality outside the band must still be checked.

For specified Laurent coefficients of a holomorphic $W$, the condition that $W$ be the complex gradient of a single-valued real field on $A$ is exactly $a_{-1}\in\mathbb R^d$. Every such field has the form $C+a_{-1}\log|z|+\operatorname{Re}F(z)$ with $C\in\mathbb R^d$ and $F:A\to\mathbb C^d$ holomorphic, so the residue $a_{-1}$ gives the logarithmic term of the harmonic primitive; it need not vanish. In particular the possible **radial** energy densities are exactly $E(r)=\sum_{n\in S} c_n r^{2n}$ for at most $d$ distinct integers $n$ with $c_n>0$, including the zero density for an empty sum. A bound on one circle alone need not give any finite Laurent support at all.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Analyticity of the complex gradient of a harmonic function](../harmonic-functions-in-the-plane/analyticity-of-the-complex-gradient.md)
- [Laurent expansion on an annulus](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/laurent-expansion.md)
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)

## Proof depends on

- [Continuous partial derivatives satisfying the Cauchy–Riemann equations give complex differentiability](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/cauchy-riemann-sufficient-condition.md)
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Blaschke factors](../../complex-analysis/analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md)

## Expansion

A good expansion links:

- A page stating that the angular Fourier coefficients of the energy are $\widehat E_k(r)=\sum_{n\in\mathbb Z}\langle a_n,a_{n+k}\rangle_{\mathbb C^d}r^{2n+k}$ for every $r\in(r_0,r_1)$.
- A page stating that, for each $k\ge0$, $s\mapsto\sum_n\langle a_n,a_{n+k}\rangle_{\mathbb C^d}s^n$ is holomorphic on $\{r_0^2<|s|<r_1^2\}$ and vanishes identically only when all its coefficients vanish.
- A page stating that a set of integers in which any $d+1$ elements contain two at distance at most $m$ is covered by at most $d$ windows $\{h,\ldots,h+m\}$, via nonzero pairwise orthogonal vectors in $\mathbb C^d$.
- A page stating that a holomorphic $W$ on the annulus is the complex gradient of a single-valued real field exactly when $a_{-1}\in\mathbb R^d$, and that the field is then $C+a_{-1}\log|z|+\operatorname{Re}F(z)$.
- A page stating that a Laurent polynomial with pairwise orthogonal coefficients outside the band realises any prescribed support inside at most $d$ windows with prescribed positive norms.
- A page stating that a [Blaschke factor](../../complex-analysis/analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md) composed with $z\mapsto z/\rho$ gives a field with energy constant on $|z|=\rho$ and infinite Laurent support.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.1, (6.4.7)–(6.4.9), printed p. 227, and the opening remark on the annulus, printed p. 228, for the setting: harmonic functions on an annulus, written in polar coordinates. The main result is derived here.
