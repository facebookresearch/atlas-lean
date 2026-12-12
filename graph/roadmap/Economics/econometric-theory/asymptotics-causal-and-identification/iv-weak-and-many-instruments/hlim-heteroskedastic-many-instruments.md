# Inconsistency of LIML and consistency of HLIM/HFUL under heteroskedasticity

With many instruments and heteroskedastic errors, LIML is generally inconsistent, while the HLIM and HFUL estimators, which delete own-observation terms from the LIML objective, are consistent and asymptotically normal with a heteroskedasticity-robust variance estimator.

**Setting.** Let $y=X\delta+\varepsilon$ with $X\in\mathbb R^{n\times G}$ containing endogenous regressors, instruments $Z\in\mathbb R^{n\times K}$ of full column rank, $P=Z(Z'Z)^{-1}Z'$ with entries $P_{ij}$, and independent observations with heteroskedastic errors. Assume $\max_iP_{ii}\le C<1$. HLIM is

$$
\hat\delta_{\mathrm{HLIM}}=\arg\min_\delta\frac{\sum_{i\ne j}(y_i-X_i'\delta)P_{ij}(y_j-X_j'\delta)}{(y-X\delta)'(y-X\delta)} .
$$

With $\bar X=[y,X]$, let $\tilde\alpha$ be the smallest eigenvalue of $(\bar X'\bar X)^{-1}\sum_{i\ne j}\bar X_iP_{ij}\bar X_j'$, fix $c>0$, put $\hat\alpha=[\tilde\alpha-(1-\tilde\alpha)c/n]/[1-(1-\tilde\alpha)c/n]$ and

$$
\hat\delta_{\mathrm{HFUL}}=\Bigl(\sum_{i\ne j}X_iP_{ij}X_j'-\hat\alpha X'X\Bigr)^{-1}\Bigl(\sum_{i\ne j}X_iP_{ij}y_j-\hat\alpha X'y\Bigr).
$$

**Theorem (Hausman, Newey, Woutersen, Chao and Swanson 2012).** Under many-weak-instrument sequences in which $K$ may grow with $n$ and the concentration measure $\mu_n^2$ satisfies $\sqrt K/\mu_n^2\to0$, with bounded fourth moments and regularity on the reduced form, HLIM and HFUL are consistent. If in addition $K/\mu_n^2$ is bounded, both are asymptotically normal, and a heteroskedasticity- and many-instrument-robust sandwich estimator of their variance is consistent. In contrast, with nonvanishing $K/n$, leverage-weighted own-observation error terms generally do not cancel from the LIML population criterion under heteroskedasticity; LIML need not be consistent.

## Expansion

- Show the jackknife numerator $\sum_{i\ne j}$ has expectation free of the own-observation term $\sum_iP_{ii}E[\varepsilon_i^2]$ that biases LIML under heteroskedasticity.
- Prove consistency from laws of large numbers for quadratic forms with zero diagonal under the rate condition.
- Establish asymptotic normality by a central limit theorem for degenerate U-statistics in the errors.
- Construct the robust variance estimator and show its consistency.

## Depends on

- [Many-instrument and many-weak-instrument asymptotic sequences](many-instrument-asymptotic-sequence.md)
- [k-class, LIML and Fuller estimators](k-class-and-liml-estimators.md)

## Proof depends on

- [Chao-Swanson consistency with many weak instruments](chao-swanson-many-weak-instruments.md)

## Sources

- J. A. Hausman, W. K. Newey, T. Woutersen, J. C. Chao, N. R. Swanson (2012). [Instrumental variable estimation with heteroskedasticity and many instruments](https://doi.org/10.3982/qe89). *Quantitative Economics* 3, 211-255.
