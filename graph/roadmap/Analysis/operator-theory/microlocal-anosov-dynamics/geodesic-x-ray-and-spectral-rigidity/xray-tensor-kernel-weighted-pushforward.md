# Tensor normal kernel as a weighted pushforward

Let $(M,g)$ be a closed connected smooth Riemannian manifold of dimension at least two whose geodesic flow on the unit tangent bundle $SM$ is Anosov and mixing for normalized Liouville measure. Let $\pi_0(x,v)=x$. For an integer $m\geq 0$, let $E=S^mT^*M$. Define $\pi_m^*f(x,v)=f_x(v,\ldots,v)$, with evaluation at $x$ alone when $m=0$. Let $\pi_{m*}$ be its distributional adjoint with respect to normalized Liouville measure on $SM$ and the metric pairing and Riemannian volume on $M$. Let $K$ be the scalar Schwartz kernel of the regularized resolvent sum $\Pi$ on $SM$, with its first variable the output variable. On open sets $U,U'\subset M$, choose smooth real orthonormal frames $(e_i)_{i=1}^r$, $(e'_j)_{j=1}^r$ of $E$, where $r$ is its rank. Set $w_i=\pi_m^*e_i$ over $U$ and $w'_j=\pi_m^*e'_j$ over $U'$. For $1\leq i,j\leq r$, the entry $K_{ij}$ of the Schwartz kernel of $\pi_{m*}\Pi\pi_m^*$ taking the $j$-th input component to the $i$-th output component satisfies, for each $h\in C_c^\infty(U\times U')$,

$$
\langle K_{ij},h\rangle=\big\langle K,(w_i\otimes w'_j)\,h\circ(\pi_0\times\pi_0)\big\rangle.
$$

Here $(w_i\otimes w'_j)(z,z')=w_i(z)w'_j(z')$, and the test function on the right is extended by zero outside $\pi_0^{-1}(U)\times\pi_0^{-1}(U')$.

## Depends on

- [Regularized resolvent sum of a mixing Anosov flow](anosov-regularized-resolvent-sum.md)
- [Symmetric tensor fields and solenoidal-potential decomposition](symmetric-tensor-fields-and-potential-solenoidal-decomposition.md)
- [Tensorial geodesic X-ray transform and solenoidal injectivity](geodesic-x-ray-transform-and-s-injectivity.md)

## Proof depends on

None.

## Sources

- C. Guillarmou, "Invariant distributions and X-ray transform for Anosov flows", J. Differential Geom. 105 (2017), 177–208, doi:10.4310/jdg/1486522813, arXiv:1408.4732v2, §3.2, the local matrix kernel computation at the start of the proof of Theorem 3.5.
