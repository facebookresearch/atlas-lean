# Taylor coefficient recursion for a scalar analytic differential equation

Let $\Omega\subseteq\mathbb C^2$ be a domain, $(a,b)\in\Omega$ and $f:\Omega\to\mathbb C$ analytic, meaning complex differentiable in each variable separately. Let $w:U\to\mathbb C$ be an analytic solution on a domain $U\subseteq\mathbb C$ containing $a$: thus $w(a)=b$ and for each $z\in U$,

$$
(z,w(z))\in\Omega,\qquad w'(z)=f(z,w(z)).
$$

For complex arguments with $(z,v_0)\in\Omega$, start with $F_1(z,v_0)=f(z,v_0)$. For each integer $j\ge1$ put

$$
F_{j+1}(z,v_0,\ldots,v_j)=\partial_z F_j(z,v_0,\ldots,v_{j-1})+
\sum_{k=0}^{j-1}v_{k+1}\,\partial_{v_k}F_j(z,v_0,\ldots,v_{j-1}).
$$

Each partial derivative varies only the indicated complex coordinate. Set $d_0=b$ and $d_j=F_j(a,d_0,\ldots,d_{j-1})$ for $j\ge1$. Then for every integer $j\ge0$ we have $d_j=w^{(j)}(a)$, with $w^{(0)}=w$, and the coefficient of $(z-a)^j$ in the Taylor series of $w$ is $d_j/j!$.

## Depends on

- [Analytic initial-value problem in the complex domain](analytic-initial-value-problem.md)
- [Topological space](../../../Topology/topological-spaces/topological-space.md): open sets.
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md): connectedness of the domains.
- [Holomorphic function](../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Complex derivative at a point](../cauchy-theory/cauchy-riemann-equations/complex-derivative.md)

## Proof depends on

- [Separate holomorphy on open sets](../several-complex-variables/hartogs-theorem-on-separate-analyticity/separate-holomorphy-on-open-sets.md): joint holomorphy on the domains of the $F_j$.
- [Holomorphy of complex coordinate derivatives](../several-complex-variables/regularity-of-holomorphic-functions-of-several-v/holomorphy-of-complex-coordinate-derivatives.md): the partial derivatives of $F_j$.
- [Holomorphic functions are infinitely differentiable](../cauchy-theory/cauchy-integral-theorem-and-formula/holomorphic-is-infinitely-differentiable.md): the successive derivatives of $w$.
- [Fréchet derivative of a sum](../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/sum.md)
- [Derivative of a product of functions with values in a normed algebra](../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): products on coordinate slices.
- [Derivative of a function into a product of normed spaces](../../calculus-in-normed-spaces/frechet-derivatives/product-valued-derivatives/derivative-of-a-function-into-a-product.md)
- [Chain rule in holomorphic coordinates](../several-complex-variables/regularity-of-holomorphic-functions-of-several-v/chain-rule-in-holomorphic-coordinates.md): the case $n=1$, $m=j+1$.
- [Taylor series of a holomorphic function on an open disc](../cauchy-theory/cauchy-integral-theorem-and-formula/taylor-series-on-open-disc.md)

## Related topics

- [Existence disc for a scalar analytic initial-value problem](existence-disc-for-an-analytic-initial-value-problem.md)
- [The divided differences at the base point are the Taylor coefficients](../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/iterate-dslope-self.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=126), author’s preliminary version of AMS Graduate Studies in Mathematics 140 (2012), §4.1, (4.1)–(4.4) and (4.6), pp. 111–112, and Theorem 4.3, (4.18)–(4.19), p. 115.
