# Law of large numbers for self-exciting portfolio defaults

Consider [self-exciting default intensities in a large portfolio](self-exciting-default-intensities-in-a-large-portfolio.md) under its standing assumptions: bounded types and initial intensities, empirical distributions converging weakly to $\pi$ and $\Lambda_\circ$, and $\varepsilon_N \to 0$. For each $N$ let $\lambda^{N,1}, \dots, \lambda^{N,N}$ be the unique non-negative solution of the intensity system ([well-posedness of the finite-portfolio default intensity system](well-posedness-of-the-finite-portfolio-default-intensity-system.md)) and $L^N$ its default rate.

**Theorem.**

1. For a type $p$ let $b_p$ solve $\dot b_p = 1 - \frac{1}{2}\sigma^2 b_p^2 - \alpha b_p$, $b_p(0) = 0$. There is a unique non-negative function $Q$ on $[0, \infty)$ with

    $$
    Q(t) = \int \beta^C \Big[ \dot b_p(t) \lambda_\circ + \int_0^t \dot b_p(t - r) \{ Q(r) + \alpha\bar\lambda \} \, dr \Big] \exp\Big[ -b_p(t) \lambda_\circ - \int_0^t b_p(t - r) \{ Q(r) + \alpha\bar\lambda \} \, dr \Big] \, \pi(dp) \, \Lambda_\circ(d\lambda_\circ),
    $$

    and with $\lambda^*_t(p, \lambda_\circ)$ $= \lambda_\circ - \alpha \int_0^t (\lambda^*_s - \bar\lambda) \, ds$ $+ \sigma \int_0^t \sqrt{\lambda^*_s} \, dW^*_s + \int_0^t Q(s) \, ds$ for a reference Brownian motion $W^*$, set

    $$
    F(t) = 1 - \int E\Big[ \exp\Big( -\int_0^t \lambda^*_s(p, \lambda_\circ) \, ds \Big) \Big] \, \pi(dp) \, \Lambda_\circ(d\lambda_\circ).
    $$

    Then $\sup_{0 \le t \le T} |L^N_t - F(t)| \to 0$ in probability for every $T > 0$.

2. In a homogeneous pool with type $p$ and initial intensity $\lambda_\circ$, $F$ is the unique solution of

    $$
    F(t) = 1 - \exp\Big[ -\alpha\bar\lambda \int_0^t b_p(t - r) \, dr - \beta^C \int_0^t F(r) \, \dot b_p(t - r) \, dr - b_p(t) \lambda_\circ \Big],
    $$

    which for $\beta^C = 0$ reduces to the classical survival formula of independent square-root intensities.

The systematic factor disappears from the limit because its loading vanishes, so the typical default rate is driven by firm-specific risk and by contagion through past defaults.

## Depends on

- [Self-exciting default intensities in a large portfolio](self-exciting-default-intensities-in-a-large-portfolio.md): the intensity system, the default times and the default rate.
- [Well-posedness of the finite-portfolio default intensity system](well-posedness-of-the-finite-portfolio-default-intensity-system.md): the system has a unique non-negative solution, so $L^N$ is well defined.

## Proof depends on

- The proof uses the prerequisites listed under Expansion.

## Expansion

A sound expansion replaces this node by one result page for each of parts 1–2, each with the hypotheses that part needs, and gives those pages the following prerequisites as pages they link.

- Uniform moment bounds $\sup_{t \le T, N} \frac{1}{N} \sum_n E[|\lambda^{N,n}_t|^q] < \infty$ (Lemma 3.4 of the source).
- Tightness criteria and weak convergence in the Skorokhod space $D([0, T])$ for the empirical measures of the pool.
- Uniqueness of the limiting martingale problem and the fixed-point equation for $Q$, identifying the limit $F$ of part 1 (Lemma 4.1 of the source for $Q$).
- The affine (Riccati) transform formula for square-root diffusions: $E[\exp(-\int_0^t \lambda_s \, ds)]$ in terms of $b_p$, used in parts 1 and 2.

## Sources

- K. Giesecke, K. Spiliopoulos and R. B. Sowers, “Default clustering in large portfolios: typical events”, *The Annals of Applied Probability* 23(1) (2013), 348–385, <https://doi.org/10.1214/12-AAP845>; the publisher's electronic reprint (differing only in pagination and typographic detail): <https://arxiv.org/abs/1104.1773v3>: Section 2 (model (2.1)–(2.4) and Assumptions 2.2–2.3), Section 3 (Lemma 3.4), Section 4 (equation (4.2), Lemma 4.1, equation (4.4), Theorem 4.2 and Remark 4.4).
