# Approximate factor model

For $i = 1, \dots, N$ and $t = 1, \dots, T$, observations $X_{it}$ follow an *approximate factor model* with $r$ factors if

$$
X_{it} = \lambda_i^{0\prime} F_t^0 + e_{it},
$$

with random factors $F_t^0 \in \mathbb{R}^r$, nonrandom loadings $\lambda_i^0 \in \mathbb{R}^r$ and idiosyncratic errors $e_{it}$; in matrix form $X = F^0 \Lambda^{0\prime} + e$, where $X$ is $T \times N$, $F^0 = (F_1^0, \dots, F_T^0)'$ and $\Lambda^0 = (\lambda_1^0, \dots, \lambda_N^0)'$. With $\|A\| = [\operatorname{tr}(A'A)]^{1/2}$, the assumptions are:

- (A) $E\|F_t^0\|^4 < \infty$ and $T^{-1}\sum_{t=1}^{T} F_t^0 F_t^{0\prime} \to \Sigma_F$ as $T \to \infty$ for some positive definite $\Sigma_F$;
- (B) $\|\lambda_i^0\| \le \bar\lambda < \infty$ and $\|\Lambda^{0\prime}\Lambda^0 / N - D\| \to 0$ as $N \to \infty$ for some positive definite $D$;
- (C) there is $M < \infty$ such that for all $N$ and $T$: $E(e_{it}) = 0$ and $E|e_{it}|^8 \le M$; $E(e_s' e_t / N) = \gamma_N(s, t)$ with $|\gamma_N(s, s)| \le M$ for all $s$ and $T^{-1}\sum_{s=1}^{T}\sum_{t=1}^{T} |\gamma_N(s, t)| \le M$; $E(e_{it} e_{jt}) = \tau_{ij,t}$ with $|\tau_{ij,t}| \le |\tau_{ij}|$ for some $\tau_{ij}$ and all $t$, and $N^{-1}\sum_{i=1}^{N}\sum_{j=1}^{N} |\tau_{ij}| \le M$; $(NT)^{-1}\sum_{i,j=1}^{N}\sum_{t,s=1}^{T} |E(e_{it} e_{js})| \le M$; and for every $(t, s)$,

    $$
    E\bigl|N^{-1/2}\sum_{i=1}^{N} [e_{is} e_{it} - E(e_{is} e_{it})]\bigr|^4 \le M;
    $$

- (D)

    $$
    E\Bigl(N^{-1}\sum_{i=1}^{N} \bigl\| T^{-1/2}\sum_{t=1}^{T} F_t^0 e_{it} \bigr\|^2\Bigr) \le M.
    $$

Here $e_t = (e_{1t}, \dots, e_{Nt})'$. Assumption (C) allows limited serial and cross-sectional correlation and heteroskedasticity of the errors, which is what makes the factor structure approximate rather than strict.

## Depends on

None: the definition uses only expectations, matrix norms and limits.

## Proof depends on

None: this page defines objects and states no result that needs a proof.

## Sources

- J. Bai and S. Ng, "Determining the number of factors in approximate factor models", *Econometrica* 70(1):191–221, 2002, <https://doi.org/10.1111/1468-0262.00273>: Section 2, equations (3)–(4) and Assumptions A–D.
