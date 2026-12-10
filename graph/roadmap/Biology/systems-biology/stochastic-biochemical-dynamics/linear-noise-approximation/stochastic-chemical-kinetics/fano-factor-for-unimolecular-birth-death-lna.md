# Fano factor of unimolecular birth–death in the linear noise approximation

For constitutive production and first-order decay $\emptyset \to X \to \emptyset$, the stationary LNA Lyapunov equation gives Fano factor $\operatorname{Var}(N)/\mathbb{E}[N] = 1$, the value of the exact [Poisson stationary law](../../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/production-degradation-chains/immigration-death-flow-poisson.md).

**Setting.** Fix constitutive production rate $k_0 > 0$ and first-order degradation rate $\gamma > 0$ in unit volume ($\Omega = 1$), with reactions $\emptyset \xrightarrow{k_0} X$ (jump $+1$, rate $k_0$) and $X \xrightarrow{\gamma} \emptyset$ (jump $-1$, rate $\gamma x$). The deterministic equilibrium is $x^* = k_0 / \gamma > 0$, with $J = -\gamma < 0$ and $B = k_0 + \gamma x^* = 2 k_0$.

**Theorem (Stationary Fano factor).** The one-dimensional stationary Lyapunov equation $2 J \Sigma^* + B = 0$ gives $\Sigma^* = k_0 / \gamma = x^*$, hence **Fano factor** $\Sigma^* / x^* = 1$.

*Remark.* All propensities are affine, so by the first-moment equation the mean of the CME solution solves the deterministic rate equation $\dot{x} = k_0 - \gamma x$.

## Depends on

- [Immigration–death stationary law](../../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/production-degradation-chains/immigration-death-flow-poisson.md)
- [Stationary Lyapunov equation of the linear noise approximation](stationary-lyapunov-equation-of-the-linear-noise-approximation.md)
- [First-moment equation of the CME and bimolecular closure discrepancy](cme-first-moment-equation-and-closure-discrepancy.md)

## Proof depends on

- [Stationary Lyapunov equation of the linear noise approximation](stationary-lyapunov-equation-of-the-linear-noise-approximation.md)
- [First-moment equation of the CME and bimolecular closure discrepancy](cme-first-moment-equation-and-closure-discrepancy.md)

## Sources

- J. Paulsson, "Summing up the noise in gene networks", *Nature* 427 (2004), 415–418, Supplementary Information, Eqs. (S4), (S7)–(S8) (one species, $H = 1$). <https://doi.org/10.1038/nature02257>
