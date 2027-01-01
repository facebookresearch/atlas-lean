# Jacobi series of the Wright–Fisher transition density with mutation

Let $\theta_1, \theta_2 > 0$, $\theta = \theta_1 + \theta_2$, let $\pi = \mathrm{Beta}(\theta_1, \theta_2)$ with density $\pi(y)$, and let $R_n$ and $\lambda_n = \frac12n(n - 1 + \theta)$ be the [Jacobi eigenbasis](../../wright-fisher-diffusion-with-mutation/jacobi-eigenbasis-with-mutation.md) of the generator $L = \frac12x(1 - x)\partial_x^2 + \frac12(\theta_1 - \theta x)\partial_x$. For $t > 0$, $x \in [0, 1]$ and $y \in (0, 1)$ define

$$f_t(x, y) = \pi(y)\Bigl(1 + \sum_{n \ge 1}e^{-\lambda_nt}R_n(x)R_n(y)\Bigr).$$

1. For every $t_0 > 0$ the series $\sum_ne^{-\lambda_nt}R_n(x)R_n(y)$ converges absolutely and uniformly on $[t_0, \infty) \times [0, 1]^2$.
2. For every solution $X$ of the [martingale problem with mutation](../../wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md) (zero selection) with $X_0 = x$, and every $t > 0$, the law of $X_t$ is $f_t(x, y)\,dy$; equivalently $f_t(x, \cdot)$ is the density of the [Beta-mixture kernel](line-of-descent-mixture-representation-of-the-tr.md) $K_t(x, \cdot)$.
3. Consequently $f_t(x, y) \ge 0$ and $\int_0^1f_t(x, y)\,dy = 1$; $f_t(x, y)\,dy \to \delta_x$ weakly as $t \downarrow 0$; and the Chapman–Kolmogorov equation $\int_0^1f_s(x, z)f_t(z, y)\,dz = f_{s+t}(x, y)$ holds for $s, t > 0$.
4. As $t \to \infty$, the ratio $f_t(x, y)/\pi(y)$ converges to $1$ uniformly in $x \in [0, 1]$, $y \in (0, 1)$, with $\sup_{x, y}|f_t(x, y)/\pi(y) - 1| = O(e^{-\lambda_1t})$ and $\lambda_1 = \theta/2$; hence $f_t(x, \cdot) \to \pi$ uniformly on compact subsets of $(0, 1)$ and in total variation. Uniform convergence of $f_t$ itself on $(0, 1)$ fails when $\pi$ is unbounded, for instance when $\theta_1 < 1$.

This is the eigenfunction expansion (1.3) of Griffiths and Spanò (2010), shown here to be the transition density of the diffusion rather than a formal solution of its Kolmogorov equations; their (2.1) is the second, mixture form of the same density.

## Depends on

- [Jacobi eigenbasis of the Wright–Fisher generator with mutation](../../wright-fisher-diffusion-with-mutation/jacobi-eigenbasis-with-mutation.md)
- [Beta-mixture marginals for every mutation Wright-Fisher solution](line-of-descent-mixture-representation-of-the-tr.md)
- [Martingale problem with selection and mutation](../../wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md)

## Expansion

1. Establish the polynomial bound in $n$ for $\sup_{x\in[0,1]}|R_n(x)|$. For the classical polynomials take $a=\theta_2-1$, $b=\theta_1-1$ and $q=\max(a,b)$. The two cases of Szegő's Theorem 7.32.1 are $\max_{[-1,1]}|P_n^{(a,b)}|=\binom{n+q}{n}$ when $q\ge-1/2$ and $O(n^{-1/2})$ when $q<-1/2$. Combine this with a polynomial bound on the orthonormal scaling factor. Use the quadratic decay in $e^{-\lambda_n t_0}$ to prove absolute and uniform convergence on $[t_0,\infty)\times[0,1]^2$ for every $t_0>0$.

2. Use the Jacobi eigenfunction moment identity to obtain $\int_{[0,1]}R_n(y)K_t(x,dy)=e^{-\lambda_nt}R_n(x)$ for the Beta-mixture marginal of every zero-selection martingale-problem solution. To bound the mixture density relative to $\pi$, show that each component ratio is bounded on $[0,1]$ by a polynomial in $n$ times $2^n$, uniformly over component indices $0\le l\le n$. Combine the fixed-count ratio with a quadratic-exponential upper bound in $n$ for the entrance weights $q_n^\theta(t)$ at fixed $t>0$. Establish that the full ratio is bounded and continuous. Use the moments and completeness to identify it with the series in $L^2(\pi)$, then use continuity to obtain pointwise equality.

3. Transfer nonnegativity and normalization from the probability mixture to the series density. For the weak limit as $t\downarrow0$, show that the entrance line count leaves every finite set and that the fixed-count binomial–Beta mixture concentrates at $x$ as the count grows, including at $x=0$ and $x=1$. Prove Chapman–Kolmogorov by justifying termwise integration of the two uniformly convergent series and applying orthonormality.

4. Isolate the first nonconstant mode, with $\lambda_1=\theta/2$, and use the polynomial bound to control the tail uniformly. Deduce the uniform $O(e^{-\lambda_1t})$ estimate for the density ratio, compact-uniform convergence of the density on $(0,1)$, and total variation convergence. Justify why uniform convergence of the density on the full open interval fails when $\pi$ is unbounded, including the case $\theta_1<1$.

## Proof depends on

- [Jacobi eigenfunction moments for the Wright–Fisher martingale problem](jacobi-transition-eigenfunction-moments.md)
- [Polynomial density ratio for a fixed mutation line count](fixed-line-count-beta-density-ratio.md)
- [Orthonormal normalization of shifted Jacobi polynomials](jacobi-and-gegenbauer-polynomials-on-0-1.md)
- [Finite and entrance transition probabilities for the mutation line-count process](transition-probabilities-q-theta-n-t-of-the-non.md)

## Sources

- R. C. Griffiths and D. Spanò, Diffusion processes and coalescent trees, in *Probability and Mathematical Genetics: Papers in Honour of Sir John Kingman*, Cambridge University Press (2010), Section 1, equations (1.3)–(1.4), and Section 2, equation (2.1). <https://arxiv.org/abs/1003.4650>
