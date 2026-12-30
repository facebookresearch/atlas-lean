# The pole criterion for the reconstructed Chow class

Let $g,n,d\ge0$ be integers with $2g-2+n>0$, and fix $\mathbf a=(a_1,\ldots,a_n)\in\{0,1\}^n$. Let $U_{g,n}^d(\mathbf a;\phi)$ be the codimension-$d$ formal reconstruction on inputs $h^{a_i}$, as defined in the [parity formula](parity-formula-for-reconstructed-strata-sum.md). Put $N=g-1+\sum_i a_i-3d$. If $N$ is odd, $U_{g,n}^d(\mathbf a;\phi)=0$. If $N$ is even, then

$$
U_{g,n}^d(\mathbf a;\phi)=\phi^{N/2}U_{g,n}^d(\mathbf a;1).
$$

In particular, if $N<0$, then $\rho(U_{g,n}^d(\mathbf a;1))=0$ in $R^d(\overline{\mathcal M}_{g,n})$, where $\rho$ is the gluing pushforward from the rational strata algebra.

## Depends on

- [The formal reconstructed strata expression](parity-formula-for-reconstructed-strata-sum.md)
- [The rational strata algebra and its Chow map](pixton-parity-decorated-strata-sum.md)

## Proof depends on

- [The Chow reconstruction limit of equivariant projective-line theory](projective-line-chow-reconstruction-limit.md)

## Proof

Write $h^0=1$ and $h^1=h$. A nonzero matrix coefficient from $h^a$ to $h^b$ with cotangent degree $m$ has $\phi$-exponent $(a-b-3m)/2$, by the powers of $\phi$ in $K(z)$. For an edge with output basis labels $b,b'$ and total cotangent degree $m$ after division by $x+y$, the exponent is $(1-b-b'-3(m+1))/2$: the inverse pairing has input label sum $1$, and its numerator has degree $m+1$. Division leaves the $\phi$-exponent unchanged. At an extra marking with label $b$ and degree $m$, the exponent is $(-b-3(m-1))/2$ because $T(z)=z(1-K(z)1)$ and its constant and linear terms are zero. The vertex theory adds exponent $(g(v)-1+\sum b)/2$, with the sum over the labels at that vertex, provided the vertex contribution is nonzero.

In one graph summand let $e$ be the number of edges, $k$ the total number of extra markings, and $M$ the sum of all cotangent degrees after the edge divisions and before forgetting extra markings. The output labels cancel against the corresponding labels in the vertex exponents. Using $\sum_v(g(v)-1)=g-1-e$, the resulting exponent is $(g-1+\sum_i a_i-3(e+M-k))/2$. Forgetting the extra markings subtracts $k$ from the degree and gluing adds $e$, so $d=e+M-k$. All nonzero terms thus have the same exponent $N/2$, which must be an integer because all coefficients are Laurent polynomials in $\phi$. This proves both strata-algebra assertions.

After applying $\rho$, the reconstruction is the codimension-$d$ component of $\Omega_{g,n}(h^{a_1},\ldots,h^{a_n})$, which is polynomial in $\phi$. If $N$ is negative and even, the only possible exponent in the reconstructed degree is strictly negative, and its Chow coefficient must be zero. If $N$ is odd the formal expression was already zero.

## Sources

- F. Janda, *Relations on $\overline{\mathcal M}_{g,n}$ via equivariant Gromov–Witten theory of $\mathbb P^1$*, Algebr. Geom. 4 (2017), [published article](https://content.algebraicgeometry.nl/2017-3/2017-3-018.pdf), (2.3), p. 316; (3.2), p. 318; (3.5) and Table 1, p. 322; and §3.5, especially (3.6)–(3.8), pp. 322–323.
