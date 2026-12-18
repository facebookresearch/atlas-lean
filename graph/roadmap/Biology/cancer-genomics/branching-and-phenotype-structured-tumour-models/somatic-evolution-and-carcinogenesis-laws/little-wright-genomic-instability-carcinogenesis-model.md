# Little-Wright theorem on a stochastic carcinogenesis model incorporating genomic instability

A generalized multistage carcinogenesis model with destabilizing mutations has a hazard given exactly by Riccati-type equations, and fits to colon cancer incidence favour two rate-limiting mutations plus genomic-instability events.

Consider a multitype continuous-time Markov model in which cells pass through $m$ mutational stages and, independently, through $w$ levels of genomic instability, each level raising the rates of subsequent mutations; cells at intermediate stages may undergo clonal expansion, and cancer is the first cell to complete all $m$ stages, with constant rates as in the source.

**Theorem (Little–Wright 2003).** Under the hypotheses above the survival function $S(t)$ (probability of no malignant cell by age $t$) is obtained exactly from the Kolmogorov forward equations of the multitype process, $S(t) = \Psi(t)$ for the solution $\Psi$ of an explicit system of Riccati-type ODEs, so the hazard

$$
h(t) = -\frac{S'(t)}{S(t)}
$$

is computable for every parameter set; maximum-likelihood fits of the model to population colon-cancer incidence select models with two rate-limiting mutations and one or more destabilizing (instability) events.

## Depends on

None.

## Proof depends on

- [Kolmogorov forward equation](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/has-deriv-at-ctmc-transition-forward.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multitype Markov model of mutation stages and instability levels
2. Exact survival function via generating functions and Riccati systems
3. Model selection results for colon cancer incidence

## Sources

- [M. P. Little and E. G. Wright, *A stochastic carcinogenesis model incorporating genomic instability fitted to colon cancer data*, Math. Biosci. 183 (2003), 111-134](https://doi.org/10.1016/s0025-5564(03)00040-3)
