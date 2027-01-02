# Roll's equivalence of exact linear beta pricing and frontier membership away from the global minimum

Expected returns of all assets are exactly linear in their betas against an index portfolio if and only if the index lies on the mean-variance frontier and is not the global minimum-variance portfolio. Tests of beta pricing therefore test non-minimum-variance frontier membership of the chosen index, on either branch of the frontier.

**Setting.** Use the assumptions and notation of [Mean-variance frontier portfolio](mean-variance-frontier-portfolio.md). Let $w_I$ be a portfolio ($\mathbf{1}^\top w_I=1$) with return $R_I$, and $\beta_{iI}=\operatorname{Cov}(R_i,R_I)/\operatorname{Var}(R_I)$, where $\operatorname{Var}(R_I)>0$ by positive definiteness of $\Sigma$.

**Theorem (Roll 1977).** The following are equivalent:

- there are constants $\gamma_0,\gamma_1$ with $E[R_i]=\gamma_0+\gamma_1\beta_{iI}$ for $i=1,\dots,n$;
- $w_I$ is a frontier portfolio different from the global minimum-variance portfolio $\Sigma^{-1}\mathbf{1}/A$.

In that case $\gamma_0=E[R_{z(I)}]$, the mean of the frontier portfolio uncorrelated with $R_I$, and

$$
\gamma_1=E[R_I]-\gamma_0.
$$

## Depends on

- [Mean-variance frontier portfolio](mean-variance-frontier-portfolio.md)

## Proof depends on

- [Black zero-beta CAPM](black-zero-beta-capm.md)
- [Mean-variance frontier portfolio](mean-variance-frontier-portfolio.md)

## Sources

- [Roll, A critique of the asset pricing theory's tests Part I (1977)](https://doi.org/10.1016/0304-405x(77)90009-5)
