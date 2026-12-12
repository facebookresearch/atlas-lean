# Knudson's two-hit theorem on the incidence of hereditary and sporadic retinoblastoma

If retinoblastoma needs two hits and carriers inherit one, a rare-event limit makes each carrier eye's tumour count Poisson with mean $m$, half of Knudson's mean per carrier; an eye is then spared with probability $e^{-m}$ and an affected carrier is bilateral with probability $(1-e^{-m})/(1+e^{-m})$.

In a carrier eye let there be $M$ retinoblasts, each of which independently receives the second hit and becomes a tumour with probability $p_M \in [0, 1]$, where $Mp_M \to m \in (0, \infty)$ as $M \to \infty$; the two eyes are independent and identically distributed. Let $K_M$ be the number of tumours in one eye. Knudson's fit uses a Poisson number of tumours per carrier with mean $m_K$, split between the eyes by a fair binomial choice; this is the same law as two independent Poisson counts of mean $m = m_K/2$ per eye.

**Theorem (Knudson 1971).** Under the hypotheses above $K_M$ converges in law to the Poisson distribution with mean $m$, and in the limit

$$
\mathbb{P}(K = 0) = e^{-m}, \qquad \mathbb{P}(\text{carrier unaffected}) = e^{-2m}, \qquad \mathbb{P}(\text{bilateral} \mid \text{affected}) = \frac{1 - e^{-m}}{1 + e^{-m}} .
$$

The limit is a derivation from the independent-cell model, and the last formula is $(1 - e^{-m})^2/(1 - e^{-2m})$. Knudson contrasts one-hit kinetics in hereditary cases with two-hit kinetics in sporadic cases. As an idealized calculation, if a single cell's two hits occur in sequence at exponential times with rates $\lambda_1 \ne \lambda_2$, the cumulative probability that both have occurred by age $t$ is $1 - \frac{\lambda_2e^{-\lambda_1t} - \lambda_1e^{-\lambda_2t}}{\lambda_2 - \lambda_1} = \tfrac12\lambda_1\lambda_2t^2(1 + O((\lambda_1 + \lambda_2)t))$, so its density and the corresponding per-cell incidence rate are $\lambda_1\lambda_2t$ to first order, while a single remaining hit at constant rate gives a constant rate.

## Depends on

None.

## Proof depends on

- [Poisson convergence in law (binomial approximation)](../../../../Probability/central-limit-theorems/poisson-limit-theorem/tendsto-binomial-poisson-approx.md)
- [Sums of independent exponential variables with distinct rates are hypoexponential](../../../../Probability/distributions/continuous/has-law-sum-hypoexp-measure.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-hit model: independent second hits in the retinoblasts of a carrier eye and the mapping to Knudson's per-carrier mean
2. Poisson limit of the tumour count and the unaffected and bilateral probabilities
3. Hypoexponential waiting time for two sequential hits and the contrast between one-hit and two-hit incidence rates

## Sources

- [A. G. Knudson, *Mutation and Cancer: Statistical Study of Retinoblastoma*, Proc. Natl. Acad. Sci. USA 68 (1971), 820-823](https://doi.org/10.1073/pnas.68.4.820)
