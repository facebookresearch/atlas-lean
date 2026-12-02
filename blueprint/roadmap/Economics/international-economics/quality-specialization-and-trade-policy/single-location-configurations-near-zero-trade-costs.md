# Single-location configurations are trade equilibria near zero trade costs

In the setting of [two-quality trade with each quality made in one country](specialized-trade-configuration.md), with $\lambda = (\lambda_L, \lambda_H) \in (0, 1]^2$, fix an assignment $\kappa\colon\{L, H\} \to \{R, P\}$ of a producing country to each quality, and let $\ell(q)$ denote the other country. All varieties of quality $q$ are produced in $\kappa(q)$, in number $n_q > 0$, so the effective numbers are $\tilde n^k_q = n_q$ if $k = \kappa(q)$ and $\tilde n^k_q = \lambda_qn_q$ otherwise. With the shares $\rho^k_q(y)$ defined from these effective numbers as in that page, a *single-location configuration for $\kappa$* is a pair $n_L, n_H > 0$ with

$$N^R\mathbb E^R[\rho^R_q] + N^P\mathbb E^P[\rho^P_q] = n_qx_q \qquad (q = L, H),$$

that is, every producer breaks even. For a vector $\tilde n$ with positive entries let

$$G^k_q(\tilde n) = N^k\,\mathbb E^k\bigl[\tilde n_q^{\theta_q - 1}\phi_q(y)/\sum_\omega\tilde n_\omega^{\theta_\omega}\phi_\omega(y)\bigr]$$

be the demand in country $k$ for one local variety of quality $q$. *(Definition used here, following the source's no-profit conditions.)* The configuration is a *trade equilibrium for $\kappa$* if, for each $q$, a single potential entrant producing $q$ in $\ell(q)$, taking the effective numbers as given, would sell strictly less than $x_q$:

$$G^{\ell(q)}_q(\tilde n^{\ell(q)}) + \lambda_qG^{\kappa(q)}_q(\tilde n^{\kappa(q)}) < x_q.$$

**Theorem.**

1. For each $\lambda \in (0, 1]^2$ there is exactly one single-location configuration for $\kappa$, and $n_Lx_L + n_Hx_H = N^R + N^P$.
2. The configuration depends continuously on $\lambda \in [1/2, 1]^2$, and at $\lambda = (1, 1)$ it is the [integrated equilibrium](integrated-equilibrium.md) $(\bar n_L, \bar n_H)$.
3. For $\lambda_q < 1$, the entry condition for $q$ holds if and only if $G^{\ell(q)}_q(\tilde n^{\ell(q)})$ ${}< G^{\kappa(q)}_q(\tilde n^{\kappa(q)})$, that is, local demand per variety is lower in the non-producing country.
4. *(Existence version of Proposition 4; derived.)* If $\bar d^{\kappa(q)}_q > \bar d^{\ell(q)}_q$ for both $q$, then there is $\delta > 0$ such that for every $\lambda \in (1 - \delta, 1)^2$ the single-location configuration for $\kappa$ is a trade equilibrium for $\kappa$.
5. Consequently, for all positive trade costs small enough: (i) if $G^R = G^P$ and $N^R > N^P$, the configuration with both qualities produced only in $R$ is a trade equilibrium; (ii) if $N^R = N^P$ and $G^R$ first-order stochastically dominates $G^P$ (as in [national demands at the integrated equilibrium](integrated-demand-comparisons.md)), the configuration with $H$ produced only in $R$ and $L$ only in $P$ is a trade equilibrium.

**Proof.** (1) Each country's purchases of $q$ are spread evenly over the $n_q$ varieties, which all come from one place, so the displayed conditions are the break-even conditions. Adding them gives the identity. The proof of part 2 of [two-quality trade with each quality made in one country](specialized-trade-configuration.md) applies verbatim, with

$$\beta_k(s) = \bigl(\mu_{k,H}(1 - s)N/x_H\bigr)^{\theta_H}/\bigl(\mu_{k,L}sN/x_L\bigr)^{\theta_L},$$

where $\mu_{k,q} = 1$ if $k = \kappa(q)$ and $\mu_{k,q} = \lambda_q$ otherwise. That proof uses only that these factors are constants in $(0, 1]$.

(2) Write the configuration as $n_L = sN/x_L$, $n_H = (1 - s)N/x_H$ with $N = N^R + N^P$, where $s = s(\lambda)$ is the unique zero of $h(s; \lambda) = \sum_k(N^k/N)\mathbb E^k[\rho^k_L] - s$. For $\lambda \in [1/2, 1]^2$ the existence bounds of that proof hold with each $\mu_{k,q}$ replaced by $1/2$ in the lower bounds. They give $\sigma > 0$, independent of $\lambda$, with $h > 0$ on $(0, \sigma)$ and $h < 0$ on $(1 - \sigma, 1)$, so $s(\lambda) \in [\sigma, 1 - \sigma]$. The integrands are continuous in $(s, \lambda)$ with values in $(0, 1)$, so $h$ is jointly continuous by dominated convergence. Then every limit point of $s(\lambda_n)$ along $\lambda_n \to \lambda^*$ is a zero of $h(\cdot; \lambda^*)$, hence equals $s(\lambda^*)$, and $s$ is continuous. At $\lambda = (1, 1)$ both countries' shares are the same function of $y$, and $h(\cdot; 1, 1)$ is the function of the autarky proof for population $N$ and the world distribution, whose zero gives the integrated equilibrium.

(3) The break-even condition of producers of $q$ in $\kappa(q)$ is

$$G^{\kappa(q)}_q(\tilde n^{\kappa(q)}) + \lambda_qG^{\ell(q)}_q(\tilde n^{\ell(q)}) = x_q,$$

because $G^k_q(\tilde n^k) = N^k\mathbb E^k[\rho^k_q]/\tilde n^k_q$ and $\lambda_q/\tilde n^{\ell(q)}_q = 1/n_q$. Subtracting it from the entry inequality gives $(1 - \lambda_q)(G^{\ell(q)}_q - G^{\kappa(q)}_q) < 0$.

(4) By (2), as $\lambda \to (1, 1)$ the effective numbers in both countries tend to $(\bar n_L, \bar n_H)$, and they stay in a compact set of positive vectors. By dominated convergence (the integrands are at most $1/\tilde n^k_q$) $G^k_q(\tilde n^k(\lambda)) \to G^k_q(\bar n) = \bar d^k_q$. The strict inequalities $\bar d^{\kappa(q)}_q > \bar d^{\ell(q)}_q$ therefore persist for $\lambda$ near $(1, 1)$, and (3) gives the entry conditions when $\lambda_q < 1$.

(5) Apply (4) with the inequalities of [national demands at the integrated equilibrium](integrated-demand-comparisons.md).

## Depends on

- [Two-quality trade with each quality made in one country](specialized-trade-configuration.md)
- [Integrated equilibrium of the two-country quality model](integrated-equilibrium.md)

## Proof depends on

- [Two-quality trade with each quality made in one country](specialized-trade-configuration.md)
- [Unique autarky equilibrium with two quality levels](../income-distribution-and-product-quality/unique-autarky-equilibrium-with-two-qualities.md)
- [National demands at the integrated equilibrium: size and income comparisons](integrated-demand-comparisons.md)
- [Dominated convergence theorem](../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section V.B, pp. 745–746 (a potential entrant in the other country "finds insufficient demand (at its optimal price) to cover its fixed costs"; Proposition 4: "Suppose $\bar d^k_q > \bar d^l_q$ ... Then, for $\tau_H$ and $\tau_L$ sufficiently close to zero, all goods of quality $q$ are produced in country $k$"; fn. 28), Corollary 1 on p. 747, Appendix D, pp. 760–761, and the no-profit conditions in Appendix E.3, pp. 762–763. **Derived and restricted:** parts 4 and 5 are an existence version. They show that the single-location configuration is a trade equilibrium for small positive trade costs, with $\delta$ shown to exist but not computed. They do not show the source's claim that every equilibrium has this pattern. The trade-equilibrium definition is this page's, following the source's no-profit conditions with a strict inequality for entrants. Read in the published version.
