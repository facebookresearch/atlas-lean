# Mean and variance of the matching estimator given covariates and treatments

In the setting of the [nearest-neighbor matching estimator](matching-estimator.md), fix the covariates $x_1, \dots, x_N$ and treatments $w_1, \dots, w_N$, with at least $M$ units in each arm and no ties among the distances used for matching. Then the match sets $J_M(i)$ and the counts $K_M(i)$ are fixed. Let $Y_1, \dots, Y_N$ be independent real random variables with $E[Y_i] = \mu_{w_i}(x_i)$ and $\mathrm{Var}(Y_i) = \sigma^2(x_i, w_i) < \infty$. Write $N_1$ and $N_0$ for the numbers of treated and control units.

**Theorem.**

1. $\sum_{i : w_i = 1} K_M(i) = M N_0$ and $\sum_{i : w_i = 0} K_M(i) = M N_1$.
2. $E[\hat\tau_M] = \overline{\tau(x)} + B_M$, where $\overline{\tau(x)} = N^{-1}\sum_i (\mu_1(x_i) - \mu_0(x_i))$ and $B_M$ is the conditional bias evaluated at $(x, w)$.
3. $$
    \mathrm{Var}(\hat\tau_M) = N^{-2}\sum_{i=1}^N (1 + K_M(i)/M)^2 \sigma^2(x_i, w_i).
    $$

**Proof.** (1.) $\sum_{i : w_i = 1} K_M(i)$ counts the pairs $(l, i)$ with $w_i = 1$ and $i \in J_M(l)$. Matches have the opposite treatment, so $w_l = 0$, and every control unit $l$ has exactly $M$ matches. Hence the count is $M N_0$. The second identity is symmetric.

(2.) By the representation $\hat\tau_M = N^{-1}\sum_i c_i Y_i$ with $c_i = (2w_i - 1)(1 + K_M(i)/M)$ fixed, and the error decomposition on [the estimator's page](matching-estimator.md) with $\varepsilon_i = Y_i - \mu_{w_i}(x_i)$, we have $\hat\tau_M = \overline{\tau(x)} + E_M + B_M$, where only $E_M = N^{-1}\sum_i c_i\varepsilon_i$ is random. By linearity of expectation, $E[E_M] = N^{-1}\sum_i c_iE[\varepsilon_i] = 0$.

(3.) For independent square-integrable variables, the variance of $\sum_i a_iY_i$ with fixed $a_i$ is $\sum_i a_i^2\mathrm{Var}(Y_i)$, since the covariances vanish. With $a_i = c_i/N$ and $c_i^2 = (1 + K_M(i)/M)^2$ this is the claim.

The source states parts 2 and 3 conditionally on the covariate matrix and the treatment vector, its equation (12), under independent and identically distributed sampling. This page states them for fixed covariates and treatments with independent outcomes, which is that conditional statement once the outcomes are shown to be conditionally independent given $(X, W)$ with these conditional moments. Part 1 is used implicitly by the source's normalizations.

## Depends on

- [Nearest-neighbor matching estimator of the average treatment effect](matching-estimator.md)

## Proof depends on

No page prerequisites beyond those under Depends on: the proof uses linearity of expectation and the variance of a sum of independent variables.

## Sources

- A. Abadie and G. W. Imbens, "Large sample properties of matching estimators for average treatment effects", *Econometrica* 74(1):235–267, 2006, <https://doi.org/10.1111/j.1468-0262.2006.00655.x>: Section 3, equations (3) and (7)–(10), and Section 3.2, equation (12).
