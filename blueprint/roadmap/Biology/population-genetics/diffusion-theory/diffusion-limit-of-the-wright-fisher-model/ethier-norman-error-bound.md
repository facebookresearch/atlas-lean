# Ethier–Norman error bound for the diffusion approximation of the Wright–Fisher model

Let $M \ge 1$ be an integer and $0 \le u, v \le 1$. In a population of $M$ haploid individuals (or $N$ diploids, with $M = 2N$) carrying alleles $A_1$ and $A_2$, with mutation probabilities $u$ for $A_1 \to A_2$ and $v$ for $A_2 \to A_1$ and no selection, the Wright–Fisher model is the Markov chain $(X_n)_{n \ge 0}$ of the proportion of $A_1$ genes, on $I_M = \{i/M : i = 0, 1, \dots, M\}$, with binomial transitions

$$\mathbb{P}\Bigl(X_{n+1} = \frac{j}{M} \Bigm| X_n = \frac{i}{M}\Bigr) = \binom{M}{j} p_i^{\,j} (1 - p_i)^{M - j}, \qquad p_i = (1 - u)\frac{i}{M} + v\Bigl(1 - \frac{i}{M}\Bigr).$$

Its approximating diffusion $(Y_t)_{t \ge 0}$ is the diffusion on $I = [0, 1]$ with backward operator

$$L = \frac{x(1 - x)}{2M}\frac{d^2}{dx^2} + \bigl(-ux + v(1 - x)\bigr)\frac{d}{dx},$$

so that one unit of diffusion time matches one generation: $Y_t = Z_{t/M}$, where $Z$ is the diffusion with backward operator $\frac12 x(1 - x)\frac{d^2}{dx^2} + \bigl(-Mux + Mv(1 - x)\bigr)\frac{d}{dx}$, the [Wright–Fisher diffusion with mutation](../neutral-wright-fisher-martingale-problem/well-posedness-of-the-mutation-martingale-proble.md) with $\theta_1 = 2Mv$ and $\theta_2 = 2Mu$. Write $\mathbb{E}_x$ for expectation with both processes started at $x$, and $\|g\|$ for the maximum of $|g|$ on $I$.

**Theorem.** For every $n \ge 0$, every $x \in I_M$ and every continuous function $f$ on $I$ with six continuous derivatives,

$$\bigl|\mathbb{E}_x[f(X_n)] - \mathbb{E}_x[f(Y_n)]\bigr| \le \max(u, v)\,\frac12\|f'\| + \frac1M\Bigl(\frac{\theta}{16}\|f''\| + \frac{1}{216\sqrt3}\|f'''\|\Bigr) + \max(u^2, v^2)\,\frac92\sum_{j=1}^{6}\|f^{(j)}\| + \frac{1}{M^2}\,\frac{7}{16}\sum_{j=2}^{6}\|f^{(j)}\|,$$

where

$$\theta = \frac{1 + 4M\max(u, v)}{1 + 2M(u + v)},$$

so that $1 \le \theta < 2$, and $\theta = 1$ when $u = v$.

## Remarks

The right side does not depend on $n$, so the bound holds uniformly in the generation; it gives the [uniform-in-time convergence as the population grows and mutation vanishes](uniform-diffusion-approximation-under-small-mutation.md). With $f(x) = 2x(1 - x)$ and $M = 2N$, the expected heterozygosity in generation $n$ of a diploid population of size $N$ differs from that of the diffusion by at most $\max(u, v) + 1/(4N)$ plus terms of higher order. With $f(x) = x$ and $u = v = 0$ the right side vanishes, so the two models have the same mean frequency in every generation.

## Proof sketch

Let $S_n f(x) = \mathbb{E}_x[f(X_n)]$ and $T_t f(x) = \mathbb{E}_x[f(Y_t)]$. The semigroup properties give the telescoping identity $S_n f - T_n f = \sum_{k=0}^{n-1} S_{n-k-1}(S_1 - T_1)T_k f$, and since each $S_m$ is a contraction, $\|S_n f - T_n f\|_M \le \sum_{k=0}^{n-1}\|(S_1 - T_1)T_k f\|_M$, the norm being the maximum over $I_M$. Taylor's theorem to sixth order for the binomial step and to third order in time for $T_1$, with $\frac{d^j}{dt^j}T_t g = T_t L^j g$, gives $\|S_1 g - T_1 g\|_M \le \sum_{j=1}^6 \gamma_j\|g^{(j)}\|$ for $g \in C^6(I)$, where the $\gamma_j$ are polynomials in $\max(u, v)$, $u + v$ and $1/M$, with $\gamma_1 = 0$ when $u = v = 0$. The [derivative decay of the semigroup](derivative-decay-of-the-wright-fisher-mutation-semigroup.md), $\|(T_k f)^{(j)}\| \le e^{-\lambda_j k}\|f^{(j)}\|$, and $\sum_{k \ge 0} e^{-\lambda_j k} < 1 + \lambda_j^{-1}$ bound the sum by $\sum_{j=1}^6 \gamma_j(1 + \lambda_j^{-1})\|f^{(j)}\|$, which does not exceed the right side above.

## Depends on

- [Well-posedness of the Wright–Fisher martingale problem with mutation](../neutral-wright-fisher-martingale-problem/well-posedness-of-the-mutation-martingale-proble.md)

## Proof depends on

- [Derivative decay of the Wright–Fisher semigroup with mutation](derivative-decay-of-the-wright-fisher-mutation-semigroup.md)
- [The Feller semigroup of the Wright–Fisher diffusion with mutation](../wright-fisher-semigroup-and-moment-duality/mutation-wf-feller-semigroup-via-polynomial-dual.md)

## Sources

- S. N. Ethier and M. F. Norman, "Error estimate for the diffusion approximation of the Wright–Fisher model", *Proceedings of the National Academy of Sciences USA* 74 (1977), 5096–5098, <https://doi.org/10.1073/pnas.74.11.5096>: the model and its diffusion (Eqs. 1–3, p. 5096), the Theorem with Eq. 7 (pp. 5096–5097), its applications (p. 5097) and its proof (Eqs. 8–21, pp. 5097–5098).
