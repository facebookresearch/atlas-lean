# Black zero-beta CAPM

Without a riskless asset, if the market portfolio is mean-variance efficient, as when all investors hold frontier portfolios, every asset's expected return is linear in its market beta, with intercept the expected return of the frontier portfolio uncorrelated with the market.

**Setting.** Use the assumptions and notation $A,B,C,D$ of [Mean-variance frontier portfolio](mean-variance-frontier-portfolio.md): $n\ge2$ risky assets, positive definite $\Sigma$, $\mu$ not a multiple of $\mathbf{1}$, unrestricted short sales and no riskless asset. The market portfolio $w_m$ is a frontier portfolio with mean $\mu_m\ne B/A$; this holds in Black's equilibrium because each investor holds a frontier portfolio and the frontier is closed under wealth-weighted averages. Let $z$ be the frontier portfolio with $\operatorname{Cov}(R_z,R_m)=0$, whose mean is

$$
\mu_z=\frac{C-B\mu_m}{B-A\mu_m}.
$$

**Theorem (Black 1972).** For every asset $i$, with $\beta_i=\operatorname{Cov}(R_i,R_m)/\operatorname{Var}(R_m)$,

$$
E[R_i]=E[R_z]+\beta_i\big(E[R_m]-E[R_z]\big),
$$

and the same relation holds for every portfolio return in place of $R_i$.

## Depends on

- [Mean-variance frontier portfolio](mean-variance-frontier-portfolio.md)

## Proof depends on

- [Mean-variance frontier portfolio](mean-variance-frontier-portfolio.md)

## Sources

- [Black, Capital market equilibrium with restricted borrowing (1972)](https://doi.org/10.1086/295472)
