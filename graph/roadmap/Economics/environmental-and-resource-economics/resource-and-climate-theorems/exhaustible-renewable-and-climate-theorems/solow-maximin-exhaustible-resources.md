# Solow maximin consumption with exhaustible resources

With Cobb-Douglas production in capital, labor and an exhaustible resource and no technical progress, a positive constant consumption level can be sustained forever exactly when the capital share exceeds the resource share.

**Setting.** Output is $Y=K^{\alpha}R^{\beta}L^{1-\alpha-\beta}$ with $\alpha,\beta>0$, $\alpha+\beta<1$, constant labor $L>0$, no depreciation, $\dot K=Y-C$, $K_0>0$, and $\int_0^\infty R_t\,dt\le S_0$ with $S_0>0$.

**Theorem (Solow 1974).** A feasible path with $C_t=\bar C>0$ for all $t$ exists if and only if $\alpha>\beta$. When $\alpha>\beta$, the maximal sustainable constant consumption is $\bar C=(1-\beta)\bar Y$ with

$$
\bar Y=\left[(\alpha-\beta)S_0\right]^{\beta/(1-\beta)}L^{(1-\alpha-\beta)/(1-\beta)}K_0^{(\alpha-\beta)/(1-\beta)},
$$

attained by investing resource rents, $\dot K=\beta Y$, so that capital grows linearly, $K_t=K_0+\beta\bar Yt$.

## Expansion

- Along the rent-investment path, output is constant and the resource input is a power of $K_0+\beta\bar Yt$ with exponent $-\alpha/\beta$.
- That resource path has finite integral iff $\alpha>\beta$; setting the integral equal to $S_0$ yields $\bar Y$.
- Show by an efficiency argument with the Hotelling condition that no constant consumption above $(1-\beta)\bar Y$ is feasible.
- For $\alpha\le\beta$, show every feasible path has consumption tending to zero along a subsequence.

## Depends on

- [Exhaustible resource extraction program](exhaustible-resource-extraction-program.md)

## Proof depends on

None.

## Sources

- [Solow (1974), Intergenerational Equity and Exhaustible Resources, Review of Economic Studies 41, 29](https://doi.org/10.2307/2296370)
