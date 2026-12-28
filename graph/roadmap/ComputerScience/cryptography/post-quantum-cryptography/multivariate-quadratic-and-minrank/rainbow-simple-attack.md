# Beullens's simple attack on two-layer Rainbow

Let $\mathcal P$ be a homogeneous two-layer Rainbow public map with parameters $(q,v_1,o_1,o_2)$, $n=v_1+o_1+o_2$, $m=o_1+o_2$, and secret flag $\mathcal O_2\subset\mathcal O_1$, $W$ as on the page on [the two-layer map](rainbow-two-layer-central-map.md). For $x\in\mathbb F_q^n$ let $D_x(y)=\mathcal P'(x,y)$ be the differential map at $x$.

1. For every fixed nonzero $x\in\mathbb F_q^n$, $D_x(\mathcal O_2)\subseteq W$ and $\dim\mathcal O_2=\dim W=o_2$. With the probability taken over the
   random choice of the secret key, the restriction $D_x|_{\mathcal O_2}\colon\mathcal O_2\to W$ is a uniformly random linear map, and it is singular
   with probability exactly

    $$1-\prod_{i=1}^{o_2}\bigl(1-q^{-i}\bigr),$$

   which is close to $1/q$; for $q=16$ and $o_2=32$ it is about $1/15.06$.
2. When $\ker D_x\cap\mathcal O_2\neq\{0\}$, a nonzero vector $y$ of that intersection satisfies $\mathcal P(y)=0$ and $D_x(y)=0$. If $D_x$ has
   rank $m$, its kernel has dimension $n-m=v_1$, and $y$ is found by solving the $m$ quadratic equations $\mathcal P(y)=0$ in $v_1$ coordinates on that
   kernel. In characteristic $2$ the vector $x$ itself lies in $\ker D_x$, and the source then solves $m-1$ equations in $n-m-1$ variables: $63$ equations
   in $31$ variables for the parameters of part 3. About $q$ random choices of $x$ suffice to meet the condition and recover a nonzero $y\in\mathcal O_2$.
3. With this attack the NIST Round-2 Rainbow Level I parameters $(q,v_1,o_1,o_2)=(16,32,32,32)$ were broken: a secret key was recovered in about 53 hours
   on one laptop.

## Expansion

A good expansion first checks parts 1 to 3 against Sections 3–5 of the source cited below, part 1 against Section 3, including the parameters
$(16,32,32,32)$ and the running time of about 53 hours. It then has pages for:

- the key-generation model of the source and the uniform distribution of $D_x|_{\mathcal O_2}$ under it, for a fixed nonzero $x$;
- the number of invertible $o_2\times o_2$ matrices over $\mathbb F_q$, which gives the product;
- the kernel of $D_x$ when $D_x$ has rank $m$, and the reduction in characteristic $2$ to $m-1$ equations in $n-m-1$ variables.

## Depends on

- [Two-layer Rainbow public map and its secret subspace flag](rainbow-two-layer-central-map.md)
- [Polar differential matrix of a quadratic map](polar-differential-matrix-of-quadratic-map.md)

## Proof depends on

- [Two-layer Rainbow public map and its secret subspace flag](rainbow-two-layer-central-map.md)
- [Vanishing of Oil-and-Vinegar polar matrices on the oil subspace](oil-subspace-vanishing-of-polar-form.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Sources

- W. Beullens, "Breaking Rainbow Takes a Weekend on a Laptop", *CRYPTO 2022*, LNCS 13508, Springer, 2022, Sections 3–5 ([DOI 10.1007/978-3-031-15979-4_16](https://doi.org/10.1007/978-3-031-15979-4_16)) (not read; unverified).
