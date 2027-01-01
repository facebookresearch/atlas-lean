# Black zero-beta CAPM

Without a riskless asset, if the market portfolio is a frontier portfolio other than the global minimum-variance portfolio, every asset's expected return is linear in its market beta, with intercept the expected return of the frontier portfolio uncorrelated with the market.

**Setting.** Use the assumptions and notation $A,B,C,D$ of [Mean-variance frontier portfolio](mean-variance-frontier-portfolio.md): $n\ge2$ risky assets, positive definite $\Sigma$, $\mu$ not a multiple of $\mathbf{1}$, unrestricted short sales and no riskless asset. Assume that the market portfolio $w_m$ is a frontier portfolio with mean $\mu_m\ne B/A$, that is, not the global minimum-variance portfolio. In Black's equilibrium it is a frontier portfolio, because each investor holds one and the frontier is closed under wealth-weighted averages, but this does not give $\mu_m\ne B/A$: for $\Sigma=I_2$, $\mu=(1,2)$ and $w_m=(\frac12,\frac12)$ both betas equal $1$, and no fully invested portfolio has beta zero. Let $z$ be the frontier portfolio with $\operatorname{Cov}(R_z,R_m)=0$, whose mean is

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
