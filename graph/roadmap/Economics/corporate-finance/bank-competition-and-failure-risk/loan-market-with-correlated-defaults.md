# Cournot loan market with correlated loan defaults

There are two dates and three classes of risk-neutral agents. A continuum of penniless entrepreneurs has reservation utilities with a continuous distribution on $\mathbb{R}_+$; $G(u)$ is the measure of entrepreneurs with reservation utility at most $u$. Each entrepreneur $i$ has a project needing a unit investment at date $0$ that pays $1 + \alpha(p_i)$ with probability $1 - p_i$ and $1 - \lambda$ with probability $p_i$, where the failure probability $p_i \in [0, 1]$ is chosen privately by the entrepreneur, the success return $\alpha$ is positive, increasing and concave with $\alpha(0) < \alpha'(0)$, and the loss given failure satisfies $0 < \lambda < 1$. Project $i$ fails when

$$
y_i = -\Phi^{-1}(p_i) + \sqrt{\rho}\,z + \sqrt{1 - \rho}\,\varepsilon_i < 0,
$$

where $\Phi$ is the standard normal distribution function, $z$ and the $\varepsilon_i$ are independent standard normal variables, and $\rho \in [0, 1]$; by the [marginal of a linear-Gaussian model](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/map-linear-add-of-indep-fun.md) with $x = \varepsilon_i$, the $1 \times 1$ matrix $F = \sqrt{1 - \rho}$ and $w \equiv 0$ (law $N(0, 0)$), $\sqrt{1 - \rho}\,\varepsilon_i$ has law $N(0, 1 - \rho)$; it is independent of $z$, so by the same page with $x = z$, $F = \sqrt{\rho}$ and $w = \sqrt{1 - \rho}\,\varepsilon_i$, the variable $\sqrt{\rho}\,z + \sqrt{1 - \rho}\,\varepsilon_i$ has law $N(0, \rho + 1 - \rho) = N(0, 1)$, and thus $\Pr(y_i < 0) = \Pr\bigl(\sqrt{\rho}\,z + \sqrt{1 - \rho}\,\varepsilon_i < \Phi^{-1}(p_i)\bigr) = p_i$.

At loan rate $r$ an entrepreneur who borrows chooses $p$ to attain $u(r) = \max_p (1 - p)(\alpha(p) - r)$. Following the source, the loan rates considered are those for which this maximizer $p(r)$ is interior and given by the first-order condition $(1 - p)\alpha'(p) - \alpha(p) + r = 0$, and $p$ and $u$ are assumed differentiable in $r$ with $p'(r) > 0$ (risk shifting) and $u'(r) = -(1 - p(r)) < 0$; the source derives these from the first-order condition and the envelope theorem, which this page takes as hypotheses. The loan demand is $L(r) = G(u(r))$; $G$ is assumed strictly increasing on the relevant range, so that $L$ is decreasing in $r$, with inverse $r(L)$.

There are $n$ identical banks funded by fully insured deposits in perfectly elastic supply at interest rate zero, with no capital and no intermediation costs. Bank $j$ chooses its loan supply $l_j$ (Cournot competition); aggregate lending $L = \sum_j l_j$ sets the loan rate $r(L)$ and hence the entrepreneurs' failure probability $p(r(L))$. A defaulted loan loses its interest and a fraction $\lambda$ of principal, so bank $j$'s payoff is $l_j\,h(L)$ with

$$
h(L) = \mathbb{E}\bigl[\max\{r(L) - (r(L) + \lambda)x, 0\}\bigr],
$$

where $x$ is the fraction of its loans that default. Functional forms and parameters are assumed to make $h$ decreasing and concave. A bank fails when $x$ exceeds the bankruptcy default rate $\hat x(L) = r(L)/(r(L) + \lambda)$, and the probability of bank failure is $q(L) = \Pr(x > \hat x(L))$.

## Depends on

- [The marginal of a linear-Gaussian model](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/map-linear-add-of-indep-fun.md)

Otherwise the definition uses only standard objects: the standard normal distribution and maximizers of real functions; the properties of $p$, $u$ and $G$ it uses are stated as hypotheses.

## Proof depends on

None: this page is a definition and has no proof.

## Sources

- D. Martinez-Miera and R. Repullo, "Does Competition Reduce the Risk of Bank Failure?", *Review of Financial Studies* 23(10):3638–3664, 2010, [doi:10.1093/rfs/hhq057](https://doi.org/10.1093/rfs/hhq057), Section 1 (entrepreneurs, the single risk factor model (1), equations (2)–(4); banks, equations (6)–(9), and the assumption that $h$ is decreasing and concave).
