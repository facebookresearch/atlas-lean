# Approximate factor models of large dimensions and their principal components estimator

For $i = 1, \dots, N$ and $t = 1, \dots, T$, the observed data follow the *factor model*

$$
X_{it} = \lambda_i^{0\prime} F^0_t + e_{it},
$$

with $r \times 1$ unobserved factors $F^0_t$, nonrandom loadings $\lambda^0_i$ and idiosyncratic errors $e_{it}$; the number $r$ of factors is fixed. In matrix form, $X = F^0 \Lambda^{0\prime} + e$ with $X$ and $e$ of size $T \times N$, $F^0 = (F^0_1, \dots, F^0_T)'$ and $\Lambda^0 = (\lambda^0_1, \dots, \lambda^0_N)'$; $C^0_{it} = \lambda_i^{0\prime} F^0_t$ is the *common component*. For a matrix $A$, $\|A\| = (\operatorname{tr} A'A)^{1/2}$.

The *principal components estimator* minimizes $(NT)^{-1} \sum_{i,t} (X_{it} - \lambda_i' F_t)^2$ over $\Lambda$ and $F$ subject to $F'F/T = I_r$. Its solution is $\tilde F = \sqrt T$ times eigenvectors of the $T \times T$ matrix $XX'$ for its $r$ largest eigenvalues, $\tilde\Lambda' = \tilde F' X / T$ and $\tilde C = \tilde F \tilde\Lambda'$ (see [the principal components solution](principal-components-solve-the-least-squares-problem.md)). Let $V_{NT}$ be the diagonal matrix of the $r$ largest eigenvalues of $(NT)^{-1} XX'$ in decreasing order.

*Assumptions* (a constant $M < \infty$ is fixed throughout):

- **A** $E\|F^0_t\|^4 \le M$ and $T^{-1} \sum_t F^0_t F^{0\prime}_t \to \Sigma_F$ in probability, positive definite.
- **B** $\|\lambda^0_i\| \le \bar\lambda$ and $\|\Lambda^{0\prime}\Lambda^0 / N - \Sigma_\Lambda\| \to 0$, positive definite.
- **C** $E e_{it} = 0$ and $E|e_{it}|^8 \le M$; the time correlations $\gamma_N(s, t) = E(N^{-1}\sum_i e_{is}e_{it})$, the cross-section correlations $\tau_{ij,t} = E(e_{it}e_{jt})$ with $|\tau_{ij,t}| \le |\tau_{ij}|$, and the joint correlations $\tau_{ij,ts} = E(e_{it}e_{js})$ have bounded averages:
  - $|\gamma_N(s,s)| \le M$ and $T^{-1}\sum_{s,t}|\gamma_N(s,t)| \le M$;
  - $N^{-1}\sum_{i,j}|\tau_{ij}| \le M$;
  - $(NT)^{-1}\sum_{i,j,t,s}|\tau_{ij,ts}| \le M$;
  - $E|N^{-1/2}\sum_i (e_{is}e_{it} - E e_{is}e_{it})|^4 \le M$.
- **D** $E\bigl(N^{-1}\sum_i \|T^{-1/2}\sum_t F^0_t e_{it}\|^2\bigr) \le M$.
- **E** $\sum_s |\gamma_N(s,t)| \le M$ and $\sum_k |\tau_{ki}| \le M$ for every $t$ and $i$.
- **F** For all $N$ and $T$:
  - for each $t$,

    $$
    E\bigl\|(NT)^{-1/2}\sum_{s=1}^T\sum_{k=1}^N F^0_s[e_{ks}e_{kt} - E(e_{ks}e_{kt})]\bigr\|^2 \le M;
    $$

  - $$
    E\bigl\|(NT)^{-1/2}\sum_{t=1}^T\sum_{k=1}^N F^0_t\lambda^{0\prime}_k e_{kt}\bigr\|^2 \le M;
    $$

  - for each $t$, as $N \to \infty$, $N^{-1/2}\sum_{i=1}^N \lambda^0_i e_{it}$ converges in distribution to $N(0, \Gamma_t)$, where

    $$
    \Gamma_t = \lim_N N^{-1}\sum_{i,j}\lambda^0_i\lambda^{0\prime}_j E(e_{it}e_{jt});
    $$

  - for each $i$, as $T \to \infty$, $T^{-1/2}\sum_{t=1}^T F^0_t e_{it}$ converges in distribution to $N(0, \Phi_i)$, where

    $$
    \Phi_i = \operatorname{plim}_T T^{-1}\sum_{s,t} E[F^0_tF^{0\prime}_s e_{is}e_{it}].
    $$

- **G** The eigenvalues of $\Sigma_\Lambda\Sigma_F$ are distinct.

Limits as $N, T \to \infty$ are simultaneous: along every path with $\min\{N, T\} \to \infty$, possibly restricted by a condition such as $\sqrt N / T \to 0$.

## Depends on

- [Principal components solve the factor least squares problem](principal-components-solve-the-least-squares-problem.md)

## Proof depends on

None: this page defines objects.

## Sources

- J. Bai, "Inferential theory for factor models of large dimensions", *Econometrica* 71(1):135–171, 2003, <https://doi.org/10.1111/1468-0262.00392>: Section 2 (model (2)–(3), the principal components estimator, limit concepts, Assumptions A–D) and Section 3 (Assumptions E–G).
