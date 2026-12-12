# Etheridge and Kurtz's genealogical (lookdown) constructions of general population models

A broad class of population models, from branching processes to Fleming-Viot and spatial models with selection, arises from particle systems with types and continuous levels whose genealogies can be read off directly.

Consider particle systems in which each individual carries a type in a Polish space $E$ and a level in $[0,\lambda)$, with births, deaths, selection and motion acting on types and levels through level-dependent rules, and let $Z^\lambda_t = \sum_i \delta_{x_i(t)}\mathbf 1_{\{u_i(t) \lt \lambda\}}$ be the counting measure of particles below level $\lambda$, normalised appropriately.

**Theorem (Etheridge and Kurtz, 2019).** For each model in the class, if at time $0$ the levels are conditionally uniform given the types, then they remain so at all times (a Markov mapping theorem applies), and the projected process

$$
X_t = \lim_{\lambda \to \infty} \frac{Z^\lambda_t}{\lambda}
$$

exists and is the desired measure-valued population process, such as the Feller and Dawson-Watanabe branching processes, Fleming-Viot and $\Lambda$-Fleming-Viot processes, models with selection and spatial models with varying population size. The level dynamics encode the genealogy of the population, so ancestral relations can be read off the particle system.

## Depends on

- [The lookdown construction: almost-sure path convergence to the Fleming–Viot process](../../../population-genetics/diffusion-theory/fleming-viot-processes/fleming-viot-duality-and-lookdown/lookdown-construction.md)
- [Infinite lookdown, de Finetti limit and the Λ-Fleming–Viot process](../../../coalescent-theory/coalescents/infinite-lookdown-de-finetti-limit-and-lambda-fl.md)

## Proof depends on

- [The finite-type lookdown directing process solves the Fleming–Viot martingale problem](../../../population-genetics/diffusion-theory/fleming-viot-processes/martingale-problem-identification-of-the-lookdow.md)
- [Poisson random measure with σ-finite intensity](../../../../Probability/infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Particle systems with types and levels, and level dynamics for births, deaths and selection.
2. Conditional uniformity of levels and the Markov mapping theorem identifying the projected measure-valued process.
3. Convergence to the classical measure-valued limits and the genealogical interpretation of levels.

## Sources

- [Etheridge and Kurtz, *Genealogical constructions of population models*, The Annals of Probability (2019)](https://doi.org/10.1214/18-AOP1266)
