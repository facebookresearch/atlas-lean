# Approximate factor model

On a probability space $(\Omega,\mu)$, let $r \in \mathbb{N}$ and let $X_{it}$ be given real-valued observations indexed by $i,t \in \mathbb{N}$. Use zero-based indices: for positive sample sizes $N,T$, the sampled observations have $i = 0, \dots, N-1$ and $t = 0, \dots, T-1$.

Observations $X_{it}$ follow an _approximate factor model_ with $r$ factors if there exist random factors $F_t^0 \in \mathbb{R}^r$, nonrandom loadings $\lambda_i^0 \in \mathbb{R}^r$ and idiosyncratic errors $e_{it}$ such that, almost surely for every $i,t$,

$$
X_{it} = \lambda_i^{0\prime} F_t^0 + e_{it},
$$

and Assumptions A–D below hold. In matrix form, almost surely for every positive $N,T$, $X = F^0 \Lambda^{0\prime} + e$, where $X$ is $T \times N$, $F^0 = (F_0^0, \dots, F_{T-1}^0)'$ and $\Lambda^0 = (\lambda_0^0, \dots, \lambda_{N-1}^0)'$. Vector norms are Euclidean. With the Frobenius matrix norm $\|A\| = [\operatorname{tr}(A'A)]^{1/2}$, the assumptions are:

- (A) Each $F_t^0$ is almost everywhere strongly measurable, $E\|F_t^0\|^4 < \infty$, and $T^{-1}\sum_{t=0}^{T-1} F_t^0 F_t^{0\prime} \to \Sigma_F$ as $T \to \infty$ for some positive definite $\Sigma_F$. The source does not specify the mode of this random-matrix convergence; convergence in probability is the interpretation used here.
- (B) $\|\lambda_i^0\| \le \bar\lambda < \infty$ for some nonnegative real $\bar\lambda$ and every $i$, and $\|\Lambda^{0\prime}\Lambda^0 / N - D\| \to 0$ deterministically as $N \to \infty$ for some positive definite $D$.
- (C) there is a nonnegative real $M < \infty$, common to (C) and (D), such that for all positive $N$ and $T$: $E(e_{it}) = 0$ and $E|e_{it}|^8 \le M$ for every $i,t$; $E(e_s' e_t / N) = \gamma_N(s, t)$ defines $\gamma_N(s,t)$, with $|\gamma_N(s, s)| \le M$ for every $s$ and $T^{-1}\sum_{s=0}^{T-1}\sum_{t=0}^{T-1} |\gamma_N(s, t)| \le M$; $E(e_{it} e_{jt}) = \tau_{ij,t}$ defines $\tau_{ij,t}$, with $|\tau_{ij,t}| \le |\tau_{ij}|$ for some real array $\tau_{ij}$ and all $i,j,t$, and $N^{-1}\sum_{i=0}^{N-1}\sum_{j=0}^{N-1} |\tau_{ij}| \le M$; $(NT)^{-1}\sum_{i,j=0}^{N-1}\sum_{t,s=0}^{T-1} |E(e_{it} e_{js})| \le M$; and for every $(t, s)$,

$$
E\bigl|N^{-1/2}\sum_{i=0}^{N-1} [e_{is} e_{it} - E(e_{is} e_{it})]\bigr|^4 \le M.
$$

Each error, its absolute eighth power, every error product appearing in these expectations, and every displayed centered-product fourth power is integrable.

- (D) for all positive $N,T$,

$$
E\Bigl(N^{-1}\sum_{i=0}^{N-1} \bigl\| T^{-1/2}\sum_{t=0}^{T-1} F_t^0 e_{it} \bigr\|^2\Bigr) \le M.
$$

The nonnegative random quantity inside this expectation is integrable.

Here $e_t = (e_{0t}, \dots, e_{N-1,t})'$.

## Expansion

Statement prerequisites:

None: the definition uses only expectations, matrix norms and limits.

Proof prerequisites:

None: this page defines objects and states no result that needs a proof.

## Sources

- J. Bai and S. Ng, "Determining the number of factors in approximate factor models", *Econometrica* 70(1):191–221, 2002, <https://doi.org/10.1111/1468-0262.00273>: Section 2, equations (3)–(4) and Assumptions A–D.
