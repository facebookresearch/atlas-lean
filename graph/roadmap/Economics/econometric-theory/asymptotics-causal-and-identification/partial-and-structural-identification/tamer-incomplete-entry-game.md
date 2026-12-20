# Tamer identification in incomplete simultaneous discrete response models

Tamer showed that a binary entry game with a region of multiple equilibria and no selection rule is an incomplete model whose implications are inequalities on outcome probabilities, yielding informative bounds, and that large-support excluded regressors restore point identification.

**Setting.** Two players: $y_1=1\{x_1'\beta_1+\Delta_1y_2+\varepsilon_1\ge 0\}$ and $y_2=1\{x_2'\beta_2+\Delta_2y_1+\varepsilon_2\ge 0\}$ with $\Delta_1,\Delta_2<0$; $(\varepsilon_1,\varepsilon_2)$ is independent of $x=(x_1,x_2)$ with a known continuous joint law of full support on $\mathbb{R}^2$. Outcomes are pure-strategy Nash equilibria. Both $(1,0)$ and $(0,1)$ are equilibria on the region $M(x)=\{-x_1'\beta_1\le\varepsilon_1<-x_1'\beta_1-\Delta_1,\ -x_2'\beta_2\le\varepsilon_2<-x_2'\beta_2-\Delta_2\}$, and no selection rule is specified. Let $U_{10}(x)$ be the region where $(1,0)$ is the unique equilibrium.

**Theorem (Tamer 2003).** The model implies the exact equalities for $\Pr(y=(1,1)\mid x)$ and $\Pr(y=(0,0)\mid x)$ given by the regions where these outcomes are the unique equilibria, and

$$
\Pr\big(\varepsilon\in U_{10}(x)\big)\le\Pr\big(y=(1,0)\mid x\big)\le\Pr\big(\varepsilon\in U_{10}(x)\big)+\Pr\big(\varepsilon\in M(x)\big),
$$

which generally bound $(\beta,\Delta)$ to a set. If for each player $k$ some component of $x_k$ excluded from the other player's index has a nonzero coefficient and, given the remaining regressors, a positive density on all of $\mathbb{R}$, and the regressors are not contained in a proper linear subspace, then $(\beta_1,\beta_2,\Delta_1,\Delta_2)$ is point identified.

## Expansion

- Characterize the equilibrium correspondence and its multiplicity region when interaction effects are negative.
- Derive the equalities and inequalities on outcome probabilities, valid for any selection rule.
- Send the excluded regressor of one player to minus infinity so that the other faces a single-agent binary choice, identifying its parameters, and then the interaction effects.

## Depends on

- [Identified set and sharpness](identified-set-and-sharp-bounds.md)

## Proof depends on

None.

## Sources

- [E. Tamer, Incomplete Simultaneous Discrete Response Model with Multiple Equilibria, Review of Economic Studies 70 (2003), 147-165](https://doi.org/10.1111/1467-937x.00240)
