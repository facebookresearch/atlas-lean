# IV-like estimands are weighted integrals of the MTR functions

In the [instrumental variable model with weakly separable selection](iv-model-with-weakly-separable-selection.md), under Assumptions I.1–I.3 and the uniform normalization of $U$, let $s$ be an IV-like specification: an identified measurable function $s : \{0, 1\} \times \mathbb{R}^{d_z} \to \mathbb{R}$ with $E[s(D, Z)^2] < \infty$.

**Theorem.** The IV-like estimand $\beta_s = E[s(D, Z) Y]$ satisfies

$$
\beta_s = E\Bigl[\int_0^1 m_0(u, X)\, \omega_{0s}(u, Z)\, du\Bigr] + E\Bigl[\int_0^1 m_1(u, X)\, \omega_{1s}(u, Z)\, du\Bigr],
$$

where $\omega_{0s}(u, z) = s(0, z)\, \mathbf{1}[u > p(z)]$ and $\omega_{1s}(u, z) = s(1, z)\, \mathbf{1}[u \le p(z)]$.

Taking $s(d, z) = (z_0 - E[Z_0])/\operatorname{Cov}(D, Z_0)$ recovers the known representation of the linear IV estimand as a weighted average of marginal treatment effects. The specifications $s$ and $c\,s$ for a constant $c \ne 0$ yield the same restriction on $m$.

## Depends on

- [Instrumental variable model with weakly separable selection, MTR functions and IV-like estimands](iv-model-with-weakly-separable-selection.md)

## Proof depends on

- [Tower property of conditional expectation](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md): the source's proof writes

    $$
    E[s(D, Z) D Y_1] = E[s(1, Z)\mathbf{1}[U \le p(Z)]\, E[Y_1 \mid U, Z]],
    $$

    because $s(D, Z) D$ is a function of $(U, Z)$, replaces $E[Y_1 \mid U, Z]$ by $m_1(U, X)$ using Assumption I.2, and then conditions on $Z$, under which $U$ is uniform on $[0, 1]$; the term in $(1 - D)Y_0$ is symmetric.

## Sources

- M. Mogstad, A. Santos and A. Torgovitsky, "Using instrumental variables for inference about policy relevant treatment parameters", *Econometrica* 86(5):1589–1619, 2018, <https://doi.org/10.3982/ECTA15463>: Section 2.3, Proposition 1 with equation (9), equation (10) and footnote 3.
