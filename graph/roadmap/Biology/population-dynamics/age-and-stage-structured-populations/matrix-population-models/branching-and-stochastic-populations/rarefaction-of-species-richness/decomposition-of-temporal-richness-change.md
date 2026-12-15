# Change in expected richness under Poisson sampling

A survey region has $k\ge1$ possible species. At each real time $t$ in an open interval, the modeled counts have independent Poisson laws with means $\lambda_i(t)=A(t)p_i(t)$. The differentiable functions $A(t)>0$ and $p_i(t)>0$ are the expected total abundance and species proportions, with $\sum_i p_i(t)=1$. No joint law across different times is needed.

Let $R(t)$ be the expected number of species with a positive count at time $t$, and put $w_i(t)=\lambda_i(t)e^{-\lambda_i(t)}$, the probability that species $i$ occurs exactly once. Then

$$
R'(t)=\left(\sum_{i=1}^k w_i(t)\right)\frac{A'(t)}{A(t)}
       +\sum_{i=1}^k w_i(t)\frac{p_i'(t)}{p_i(t)}.
$$

The first term is the contribution of changing expected abundance at fixed proportions; the second is the contribution of changing composition. The identity is about the expectation in this Poisson model; nothing is asserted about richness conditional on a fixed number of individuals.

## Depends on

- [Poisson law](../../../../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure.md), for the distribution of each species count.

## Proof depends on

- [Poisson point probabilities](../../../../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure-real-singleton.md), at counts zero and one, to express expected richness and its weights.

## Expansion

This is a derived proof, not part of the statement. By the Poisson point probabilities, species $i$ is absent with probability $e^{-\lambda_i(t)}$, so $R(t)=\sum_i\bigl(1-e^{-\lambda_i(t)}\bigr)$, a finite sum of differentiable functions. Its derivative is $\sum_i e^{-\lambda_i(t)}\lambda_i'(t)$, which equals $\sum_i w_i(t)\,\lambda_i'(t)/\lambda_i(t)$, and $\lambda_i'/\lambda_i=A'/A+p_i'/p_i$ gives the identity. These are the source's steps for the marginal Poisson expectations, with $\lambda_i(t)$ in place of $n_tp_{it}$: expected richness is $k$ minus the expected number of absent species, the derivative of each Poisson point probability as in the proof of Lemma 1, the sum over counts in the proof of Theorem 1, and the split of equation (15).

The derivative describes a model expectation, not the observed change between two surveys, and $A(t)$ is a real-valued Poisson mean, not an integer sample size. The source states Lemma 1 and Theorem 1 for richness conditional on a fixed sample size only as approximations, through the Poisson limit of equations (7) and (8); no fixed-count derivative and no approximation-error bound follow from the identity here. For the distinct fixed-count experiment, see [expected richness lost when a sample is reduced](expected-rarefied-richness-and-sample-coverage.md).

## Sources

- H. Shimadzu, [“On species richness and rarefaction: size- and coverage-based techniques quantify different characteristics of richness change in biodiversity”](https://doi.org/10.1007/s00285-018-1255-5), *Journal of Mathematical Biology* 77 (2018), 1363–1381: Section 2, Definition 1 and equation (1), p. 1365 (richness counts the species present); Section 3.1, p. 1366 (independent Poisson counts); Section 3.4, equations (7)–(9), pp. 1368–1369 (the Poisson limit for a fixed sample size, the marginal expectations $\sum_i\gamma_j(\Lambda_i)$ and expected richness $k-\mathbb E[S_0]$); Section 5, Lemma 1 and its proof, pp. 1372–1373 (the derivative of a Poisson point probability), Theorem 1 and its proof, and equation (15), p. 1373 (singleton weights, the abundance term and the composition term).
