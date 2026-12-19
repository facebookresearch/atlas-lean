# Weitz-Hartman-Levin coevolutionary arms races between bacteria and bacteriophage

Coevolution of bacterial receptor traits and phage host-range traits can produce escalating arms races and evolutionary branching, diversifying both bacteria and phage into coexisting strains.

Let bacteria with trait $x$ (receptor or resistance) and phage with trait $y$ (adsorption/host range) interact in a chemostat-type model with resource-limited bacterial growth, trait-dependent adsorption rate $\phi(x, y)$ and trade-offs (costs of resistance in bacterial growth and of host range in phage). Invasion fitnesses of rare mutants are evaluated at the ecological equilibrium of the residents, and traits evolve by the canonical equation of adaptive dynamics.

**Theorem (Weitz, Hartman and Levin, 2005).** For trade-offs in a range identified in the source, the coevolutionary dynamics has a singular point that is convergence stable but evolutionarily unstable for one or both partners, so evolutionary branching occurs and bacteria and phage diversify into multiple coexisting strains; for other trade-offs the traits escalate in an arms race or converge to a coevolutionarily stable state:

$$
\dot x = \mu_B\,\partial_{x'}s_B(x'; x, y)\big|_{x' = x}, \qquad \dot y = \mu_P\,\partial_{y'}s_P(y'; x, y)\big|_{y' = y}.
$$

Diversification thus arises from the ecological feedback of the bacteria–phage interaction itself.

## Depends on

None.

## Proof depends on

- [Canonical equation of adaptive dynamics](../../../Biology/population-dynamics/classification-of-adaptive-dynamics-singular-str/canonical-equation-of-adaptive-dynamics.md)
- [Evolutionary branching point](../../../Biology/population-dynamics/classification-of-adaptive-dynamics-singular-str/branching-point.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Ecological bacteria–phage model with continuous traits and trade-offs.
2. Coevolutionary invasion fitness and canonical-equation dynamics.
3. Conditions for arms races, coevolutionary stability and evolutionary branching.

## Sources

- [J. S. Weitz, H. Hartman and S. A. Levin, *Coevolutionary arms races between bacteria and bacteriophage*, Proc. Natl. Acad. Sci. USA 102 (2005), 9535-9540](https://doi.org/10.1073/pnas.0504062102)
