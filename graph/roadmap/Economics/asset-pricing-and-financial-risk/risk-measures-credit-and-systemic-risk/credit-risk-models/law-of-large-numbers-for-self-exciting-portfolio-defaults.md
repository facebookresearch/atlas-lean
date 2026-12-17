# Law of large numbers for self-exciting portfolio defaults

Consider [self-exciting default intensities in a large portfolio](self-exciting-default-intensities-in-a-large-portfolio.md) under its standing assumptions: bounded types and initial intensities, empirical distributions converging weakly to $\pi$ and $\Lambda_\circ$, and $\varepsilon_N \to 0$. Part 1 also needs the contagion coefficient $\beta^C$ to be the same for all firms, and the types and the initial intensities to be asymptotically independent, as stated there. For each $N$ let $\lambda^{N,1}, \dots, \lambda^{N,N}$ be the unique non-negative solution of the intensity system ([well-posedness of self-exciting default intensities](well-posedness-of-self-exciting-default-intensities.md)) and $L^N$ its default rate.

**Theorem.**

1. For a type $p$ let $b_p$ solve $\dot b_p = 1 - \frac{1}{2}\sigma^2 b_p^2 - \alpha b_p$, $b_p(0) = 0$. There is a unique non-negative function $Q$ on $[0, \infty)$ with

    $$
    Q(t) = \int \beta^C \Big[ \dot b_p(t) \lambda_\circ + \int_0^t \dot b_p(t - r) \{ Q(r) + \alpha\bar\lambda \} \, dr \Big] \exp\Big[ -b_p(t) \lambda_\circ - \int_0^t b_p(t - r) \{ Q(r) + \alpha\bar\lambda \} \, dr \Big] \, \pi(dp) \, \Lambda_\circ(d\lambda_\circ),
    $$

    and with $\lambda^*_t(p, \lambda_\circ)$ $= \lambda_\circ - \alpha \int_0^t (\lambda^*_s - \bar\lambda) \, ds$ $+ \sigma \int_0^t \sqrt{\lambda^*_s} \, dW^*_s + \int_0^t Q(s) \, ds$ for a reference Brownian motion $W^*$, set

    $$
    F(t) = 1 - \int E\Big[ \exp\Big( -\int_0^t \lambda^*_s(p, \lambda_\circ) \, ds \Big) \Big] \, \pi(dp) \, \Lambda_\circ(d\lambda_\circ).
    $$

    If all firms have the same contagion coefficient, $\beta^C_{N,n} = \beta^C$ for all $N$ and $n$, and the joint empirical laws $\frac{1}{N} \sum_{n=1}^N \delta_{(p^{N,n}, \lambda^{N,n}_\circ)}$ of type and initial intensity converge weakly to $\pi \otimes \Lambda_\circ$, then $\sup_{0 \le t \le T} |L^N_t - F(t)| \to 0$ in probability for every $T > 0$. In this case $Q(t) = \beta^C F'(t)$ is the contagion drift of every firm. For unequal coefficients the function $Q$ still exists, but the contagion drift of a firm of type $p$ is its own $\beta^C$ times the time derivative of the limiting default rate, not the average $Q$, so $F$ need not be the limit. Convergence of the two marginals alone is not enough, because the limit then depends on how types and initial intensities are paired.

2. In a homogeneous pool with type $p$ and initial intensity $\lambda_\circ$, $F$ is the unique solution of

    $$
    F(t) = 1 - \exp\Big[ -\alpha\bar\lambda \int_0^t b_p(t - r) \, dr - \beta^C \int_0^t F(r) \, \dot b_p(t - r) \, dr - b_p(t) \lambda_\circ \Big],
    $$

    which for $\beta^C = 0$ reduces to the classical survival formula of independent square-root intensities.

The systematic factor disappears from the limit because its loading vanishes, so the typical default rate is driven by firm-specific risk and by contagion through past defaults.

## Depends on


- [Self-exciting default intensities in a large portfolio](self-exciting-default-intensities-in-a-large-portfolio.md): the intensity system, the default times and the default rate.
- [Well-posedness of self-exciting default intensities](well-posedness-of-self-exciting-default-intensities.md): the system has a unique non-negative solution, so $L^N$ is well defined.
- [Riccati coefficient for default survival](default-survival-riccati-coefficient.md)

## Proof depends on


- The proof uses the prerequisites listed under Expansion.
- [Uniform moment bounds for portfolio default intensities](uniform-portfolio-intensity-moments.md)
- [Existence and uniqueness of the portfolio contagion fixed point](portfolio-contagion-fixed-point.md)
- [Affine survival transform for the limiting square-root intensity](affine-transform-for-default-survival.md)

## Expansion

Separate part 1 (uniform convergence in probability of the portfolio default rate on each finite horizon) from part 2 (the homogeneous-pool Volterra equation, its uniqueness, and the explicit no-contagion specialization), with the hypotheses and proof links specific to each result.

- Define the survivor empirical measure and its state space. State the compact-containment and time-regularity estimates and the tightness criterion they support in the Skorokhod path space (Lemmas 6.1–6.4), then account for weak convergence of its laws (Proposition 8.1).
- State the limiting generator and the martingale identity for subsequential limits (Lemma 5.1), and state uniqueness of the limiting martingale problem (Lemma 7.1). The fixed-point page establishes existence and uniqueness of the continuous nonnegative $Q$, but does not identify the limiting measure. Verify that the survival-weighted measure solves the martingale problem (Lemma 8.2), then recover $F$ from its mass and justify the upgrade to uniform convergence in probability (Theorem 4.2).
- Use the hypothesis of part 1 that the initial empirical type–intensity measures converge weakly to $\pi\otimes\Lambda_\circ$ for the initial law in Proposition 8.1. The two marginal weak limits of the standing assumptions alone do not establish it. Use the common value of $\beta^C$ to identify the contagion drift $\beta^C F'(t)$ of each limiting intensity with $Q(t)$; the fixed-point page treats $Q$ for every type distribution, without this identification.
- For part 2, use the affine transform and the homogeneous relation between $Q$ and the derivative of $F$ to derive the Volterra equation, its uniqueness, and the zero-contagion formula (Remarks 4.3–4.4).

## Sources

- K. Giesecke, K. Spiliopoulos and R. B. Sowers, “Default clustering in large portfolios: typical events”, *The Annals of Applied Probability* 23(1) (2013), 348–385, <https://doi.org/10.1214/12-AAP845>; the publisher's electronic reprint (differing only in pagination and typographic detail): <https://arxiv.org/abs/1104.1773v3>: Section 2 (model (2.1)–(2.4) and Assumptions 2.2–2.3), Section 3 (Lemma 3.4), Section 4 (equation (4.2), Lemma 4.1, equation (4.4), Theorem 4.2 and Remark 4.4).
