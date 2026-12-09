# Instrumental variable model with weakly separable selection, MTR functions and IV-like estimands

The observables are an outcome $Y \in \mathbb{R}$, a binary treatment $D \in \{0, 1\}$ and covariates $Z = (X, Z_0) \in \mathbb{R}^{d_z}$, where $X$ are controls and $Z_0$ are instruments. The unobservables are potential outcomes $Y_0, Y_1$ and a selection variable $U$, with

$$
Y = D Y_1 + (1 - D) Y_0, \qquad D = \mathbf{1}[\nu(Z) - U \ge 0]
$$

for an unknown function $\nu$. The model maintains

- (I.1) $U$ is independent of $Z_0$ conditional on $X$;
- (I.2) $E[Y_d \mid Z, U] = E[Y_d \mid X, U]$ and $E[Y_d^2] < \infty$ for $d \in \{0, 1\}$;
- (I.3) $U$ is continuously distributed conditional on $X$;

and the normalization that $U$ is uniformly distributed on $[0, 1]$ conditional on $Z$ (replacing $U$ by $F_{U \mid X}(U \mid X)$ and $\nu(Z)$ by $F_{U \mid X}(\nu(Z) \mid X)$, which leaves the model's content unchanged under (I.1) and (I.3)). The propensity score is then $p(z) = P(D = 1 \mid Z = z) = \nu(z)$.

- The *marginal treatment response (MTR) functions* are $m_d(u, x) = E[Y_d \mid U = u, X = x]$ for $d \in \{0, 1\}$; the pair is $m = (m_0, m_1)$, and $m_1 - m_0$ is the marginal treatment effect.
- A *target parameter* is a quantity of the form

    $$\beta^\star = E\Bigl[\int_0^1 m_0(u, X)\, \omega_0^\star(u, Z)\, d\mu^\star(u)\Bigr] + E\Bigl[\int_0^1 m_1(u, X)\, \omega_1^\star(u, Z)\, d\mu^\star(u)\Bigr]$$

    with identified weight functions $\omega_0^\star, \omega_1^\star$ and an integrating measure $\mu^\star$ on $[0, 1]$ chosen by the researcher. For example $\omega_1^\star = 1$, $\omega_0^\star = -1$ and Lebesgue $\mu^\star$ give the average treatment effect, and a Dirac $\mu^\star$ at $u$ with the same weights gives the marginal treatment effect at $u$ averaged over $X$.

- An *IV-like specification* is an identified (or known) measurable function $s : \{0, 1\} \times \mathbb{R}^{d_z} \to \mathbb{R}$ with $E[s(D, Z)^2] < \infty$, and its *IV-like estimand* is $\beta_s = E[s(D, Z) Y]$. With $s(d, z) = (z_0 - E[Z_0]) / \operatorname{Cov}(D, Z_0)$ for scalar $Z_0$ and $\operatorname{Cov}(D, Z_0) \ne 0$, $\beta_s$ is the linear IV slope $\operatorname{Cov}(Y, Z_0)/\operatorname{Cov}(D, Z_0)$; ordinary least squares and two-stage least squares coefficients are also IV-like estimands.

## Depends on

None: the definition uses only standard probability and linear-algebra notation (random variables, conditional distributions and expectations, Euclidean vectors).

## Proof depends on

None: this page defines objects and states no result that needs a proof. The normalization of $U$ to be uniform given $Z$ is justified in the source by the probability integral transform under Assumptions I.1 and I.3.

## Sources

- M. Mogstad, A. Santos and A. Torgovitsky, "Using instrumental variables for inference about policy relevant treatment parameters", *Econometrica* 86(5):1589–1619, 2018, <https://doi.org/10.3982/ECTA15463>: Section 2.1 with equations (1)–(5) and Assumptions I, Section 2.2 with equation (6) and Table I, and Section 2.3 with equations (7)–(10) and Table II.
