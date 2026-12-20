# Optimal information for Hardy recovery on a smaller disk

Fix $0<R<1$ and an integer $n\ge0$. An unknown holomorphic function $f(z)=\sum_{j\ge0}a_jz^j$ on the unit disk satisfies $\|f\|_{H^2}^2:=\sum_j|a_j|^2\le1$. Here $H^2$ is the Hilbert space of the holomorphic functions on the unit disk with finite norm, with inner product $\langle f,g\rangle=\sum_j\bar a_jb_j$ for $g(z)=\sum_jb_jz^j$. We want its entire restriction to $|z|\le R$, measured in uniform norm. A deterministic strategy may select at most $n$ bounded complex-linear functionals on $H^2$, each depending arbitrarily on the preceding exact answers. Its reconstruction from the answers need not be linear or holomorphic. The least possible worst-case uniform error is

$$e_n(R)=\frac{R^n}{\sqrt{1-R^2}}.$$

It is attained by reading the first $n$ Taylor coefficients and returning their partial sum. For fixed, nonadaptive measurements the span of the Riesz representers is called their information space $E$. The **only** optimal such space is $E_n=\operatorname{span}\{1,z,\ldots,z^{n-1}\}$ (the zero space for $n=0$). Thus invertible linear combinations of these readings work just as well; uniqueness does not mean uniqueness of an ordered list or of a reconstruction rule. For $n\ge1$, if the fixed measurements allow worst-case error at most $e$, their orthogonal projection satisfies

$$\|P_E-P_{E_n}\|_{\rm HS}^2\le\frac{2(e^2-e_n(R)^2)}{R^{2n-2}(1-R^2)}.$$

Here $P_E$ is the orthogonal projection onto $E$, and $\|T\|_{\rm HS}^2=\sum_{i,j\ge0}|\langle z^i,Tz^j\rangle|^2$ is the squared Hilbert–Schmidt norm of the matrix of $T$ in the monomial basis.

There is an exact formula for fixed point and jet measurements. At distinct points $a_1,\ldots,a_l$ in the open unit disk, prescribe derivatives of orders $0$ through $m_i-1$ at $a_i$, with $\sum_i m_i=n$. Put $B(z)=\prod_i ((z-a_i)/(1-\bar a_i z))^{m_i}$. Their optimal worst-case error is

$$\frac{\max_{|z|=R}|B(z)|}{\sqrt{1-R^2}}.$$

For $n\ge1$ it equals the unrestricted optimum exactly when every measurement is part of the order-$(n-1)$ jet at the origin. For $n\ge2$ distinct point values alone have infimum $e_n(R)$ but no choice of $n$ distinct nodes attains it. No claim of robustness to noise in coalescing samples is made.

## Depends on

- [Hardy-space point evaluation as a Taylor series](../../complex-analysis/analytic-function-spaces/hardy-space/hardy-eval-eq-tsum.md)
- [Szegő kernel of the Hardy space](../../complex-analysis/analytic-function-spaces/hardy-space/szego-kernel.md)
- [Riesz representation theorem for Hilbert spaces](../../hilbert-spaces/riesz-representation-hilbert.md)
- [Closed subspaces as ranges of orthogonal projections](../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)
- [Squared Hilbert–Schmidt norm of a matrix](../../operator-theory/compact-and-fredholm/hilbert-schmidt-operators/hs-norm-sq.md)
- [Blaschke factors](../../complex-analysis/analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md)
- [Blaschke products](../../complex-analysis/analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-product.md)

## Proof depends on

- [Reproducing property of the Szegő kernel](../../complex-analysis/analytic-function-spaces/hardy-space/hardy-eval-clm-apply.md)
- [Squared norm of the Szegő kernel](../../complex-analysis/analytic-function-spaces/hardy-space/norm-sq-szego-kernel.md)
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../complex-analysis/cauchy-theory/maximum-modulus-principle.md)

## Expansion

- For fixed measurements with information space $E$, the optimal worst-case error on $|z|\le R$ is $\max_{|z|=R}\|(I-P_E)k_z\|$, and an adaptive strategy is no better than the fixed list it asks on the all-zero answers.
- Derivatives of each fixed order at a point of the open disk are bounded linear functionals on $H^2$.
- Multiplication by a finite Blaschke product $B$ is an isometry of $H^2$ onto the functions in $H^2$ that vanish at the zeros of $B$ to at least their orders.

## Sources

- The main result is derived here.
