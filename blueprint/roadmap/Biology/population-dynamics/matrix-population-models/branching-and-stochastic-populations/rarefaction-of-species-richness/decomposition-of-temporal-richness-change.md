# Change in expected richness under Poisson sampling

A survey region has $k\ge1$ possible species. At each real time $t$ in an open interval, the modeled counts have independent Poisson laws with means $\lambda_i(t)=A(t)p_i(t)$. The differentiable functions $A(t)>0$ and $p_i(t)>0$ are the expected total abundance and species proportions, with $\sum_i p_i(t)=1$. No joint law across different times is needed.

Let $R(t)$ be the expected number of species with a positive count at time $t$, and put $w_i(t)=\lambda_i(t)e^{-\lambda_i(t)}$, the probability that species $i$ occurs exactly once. Then

$$
R'(t)=\left(\sum_{i=1}^k w_i(t)\right)\frac{A'(t)}{A(t)}
       +\sum_{i=1}^k w_i(t)\frac{p_i'(t)}{p_i(t)}.
$$

The first term is the contribution of changing expected abundance at fixed proportions; the second is the contribution of changing composition. The [Poisson point probabilities](../../../../../Probability/central-limit-theorems/poisson-prob-measure-real-singleton.md) give $R(t)=\sum_i(1-e^{-\lambda_i(t)})$. Differentiating this finite sum gives $\sum_i e^{-\lambda_i(t)}\lambda_i'(t)$, and substituting $\lambda_i=A p_i$ gives the identity.

The derivative describes a model expectation, not the observed change between two surveys. In particular, $A(t)$ is a real-valued Poisson mean, not an integer sample size. Using the same expression for richness conditional on a fixed count requires a Poisson approximation; no exact fixed-count derivative or approximation-error bound is asserted here. For the distinct fixed-count experiment, see [expected richness lost when a sample is reduced](expected-rarefied-richness-and-sample-coverage.md).

## Depends on

- [Poisson law](../../../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure.md), for the distribution of each species count.

## Proof depends on

- [Poisson point probabilities](../../../../../Probability/central-limit-theorems/poisson-prob-measure-real-singleton.md), at counts zero and one, to express expected richness and its weights.

## Sources

- H. Shimadzu, [“On species richness and rarefaction: size- and coverage-based techniques quantify different characteristics of richness change in biodiversity”](https://doi.org/10.1007/s00285-018-1255-5), *Journal of Mathematical Biology* 77 (2018), 1363–1381. “Ecological communities” gives the independent Poisson count model; Definition 1 counts represented species. Under “Components of richness change,” the proof of Theorem 1 differentiates the Poisson expression, and equation (15) separates abundance and composition. Equations (7)–(8) identify where the paper uses a Poisson approximation for fixed sample size.
