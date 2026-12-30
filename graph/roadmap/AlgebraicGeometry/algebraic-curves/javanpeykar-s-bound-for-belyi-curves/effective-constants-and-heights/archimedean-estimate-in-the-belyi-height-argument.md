# Archimedean estimate in the Belyi height argument

Let $K$ be a number field and $Y$ a smooth projective geometrically connected curve of genus $g\ge 1$ over $K$. Let $\pi_K:Y\to\mathbb P^1_K$ be a finite map of degree $d$ unramified away from $0,1,\infty$. Let $0<a\le 2/3$ be rational, with all points above $a$ rational over $K$, and fix $b\in Y(K)$ above $a$.

Suppose the normalization of $\mathbb P^1_{\mathcal O_K}$ in $K(Y)$ is finite, flat and surjective over the projective line, with every vertical branch component of residue characteristic at most $d$. Assume that the minimal resolution $\mathcal Y'$ of this normalization is semistable over $\mathcal O_K$.

For each embedding $\sigma:K\hookrightarrow\mathbb C$, let $\|d\pi_K\|_{\mathrm{Ar},\sigma}(\sigma b)$ be the Arakelov norm at $\sigma b$ of the differential of the pullback of the affine coordinate. Javanpeykar's proof of Theorem 4.5.1 gives the following estimate as its last displayed claim, with the sum over all complex embeddings:

$$
\frac{1}{[K:\mathbb Q]}\sum_{\sigma:K\hookrightarrow\mathbb C}
-\log\|d\pi_K\|_{\mathrm{Ar},\sigma}(\sigma b)
\le 6378027\,\frac{d^5}{g}+2.
$$

The estimate is unverified over the full rational interval. The auxiliary bound in Lemma 4.4.1 has hypothesis $4/5\le y\le 1$ for an imaginary-axis lift $iy$ with $\lambda(iy)=a$, where $\lambda$ is the modular lambda function. It is not a bound for arbitrary $y>0$.

## Depends on

- [Belyi map](../is-belyi-map.md)
- [Models of covers of the projective line with small vertical branch locus](../belyi-covers-and-their-models/wild-models-of-covers.md)
- [Arakelov metrics](../../arakelov-invariants-of-curves/arakelov-green-function-proof/arakelov-metrics.md)

## Proof depends on

- [Belyi covers of the modular curve $X(2)$ and their cusp charts](../belyi-cover-of-x2.md)
- [Bound for the Arakelov–Green function of a Belyi cover](../green-functions-and-the-jorgenson-kramer-bound/green-function-bound-for-belyi-covers.md)

## Expansion

An estimate covering lifts outside $4/5\le y\le 1$, including the missing case $a=1/3$ on the standard imaginary-axis branch, or a replacement bound sufficient for the height estimate.

## Sources

- A. Javanpeykar, [*Polynomial bounds for Arakelov invariants of Belyi curves*](https://msp.org/ant/2014/8-1/ant-v8-n1-p04-s.pdf), *Algebra & Number Theory* 8 (2014), 89–140, proof of Theorem 4.5.1, pp. 121–122 (scope and final display on p. 122), and §4.4, Lemma 4.4.1 (restricted interval).
