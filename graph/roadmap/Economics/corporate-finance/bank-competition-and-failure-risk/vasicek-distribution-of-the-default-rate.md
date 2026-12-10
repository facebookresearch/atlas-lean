# Distribution of the loan default rate in the single risk factor model

In the [Cournot loan market with correlated loan defaults](loan-market-with-correlated-defaults.md), let a continuum of borrowers all choose the failure probability $p \in (0, 1)$, and let $\rho \in (0, 1)$. Following the source, which treats the borrowers as a continuum and appeals to the law of large numbers, take the fraction $x$ of loans that default, given the systematic factor $z$, to be

$$
x = \Phi\!\left(\frac{\Phi^{-1}(p) - \sqrt{\rho}\,z}{\sqrt{1 - \rho}}\right),
$$

and its distribution function on $(0, 1)$ is

$$
F(x) = \Phi\!\left(\frac{\sqrt{1 - \rho}\,\Phi^{-1}(x) - \Phi^{-1}(p)}{\sqrt{\rho}}\right).
$$

$F$ is continuous and increasing with $\lim_{x \to 0} F(x) = 0$ and $\lim_{x \to 1} F(x) = 1$, its mean is $\mathbb{E}(x) = p$, and $\partial F/\partial p < 0$, so a higher $p$ shifts the default rate up in the sense of first-order stochastic dominance. Consequently the probability of bank failure at aggregate lending $L$ is

$$
q(L) = 1 - F(\hat x(L)) = \Phi\!\left(\frac{\Phi^{-1}(p(r(L))) - \sqrt{1 - \rho}\,\Phi^{-1}(\hat x(L))}{\sqrt{\rho}}\right).
$$

## Depends on

- [Cournot loan market with correlated loan defaults](loan-market-with-correlated-defaults.md)

## Proof depends on

No page of this wiki. Given $z$, the default fraction is the conditional failure probability, by the model's convention for a continuum of borrowers; $F$ follows from the monotone change of variables $x \mapsto z$ in the standard normal factor, and $q(L)$ is $1 - F$ at the bankruptcy default rate.

## Sources

- D. Martinez-Miera and R. Repullo, "Does Competition Reduce the Risk of Bank Failure?", *Review of Financial Studies* 23(10):3638–3664, 2010, [doi:10.1093/rfs/hhq057](https://doi.org/10.1093/rfs/hhq057), Section 1.1, equation (5) and the properties stated after it, and equation (13).
