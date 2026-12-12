# Hamilton-May theorem: dispersal is evolutionarily stable in stable habitats

In a saturated habitat of identical sites, dispersal is favoured even without environmental variation: in the infinite-seed limit the evolutionarily stable dispersal fraction is 1/(2 − p).

Consider infinitely many identical sites, each held by one adult that dies each generation. Each adult produces seeds of which a fraction $v \in [0, 1]$ disperses, survives dispersal with probability $p \in (0, 1]$ and lands on a uniformly random site; the rest stay home. Each site is won by one seed drawn uniformly from those present. Assume the resident dispersal fraction satisfies $v \in (0, 1]$, and work in the infinite-propagule (mean-field) limit, in which every site receives seeds in proportion to their expected numbers, so no site is left vacant and a site with local seeds $1 - v'$ and immigrants $pv$ (per unit of seed production) is won by a local seed with probability $(1 - v')/(1 - v' + pv)$.

**Theorem (Hamilton and May, 1977).** A rare mutant with dispersal fraction $v'$ in a resident population with fraction $v$ secures on average

$$
W(v', v) = \frac{1 - v'}{1 - v' + pv} + \frac{pv'}{1 - v + pv}
$$

sites per generation. Since $\partial_{v'}W(v, v) = 0$ exactly at $v^* = 1/(2 - p)$ and $W(\cdot, v^*)$ is strictly concave, $v^* = 1/(2 - p) \ge 1/2$ is the unique evolutionarily stable dispersal fraction; the strategy $v = 0$ is excluded from the resident range because a fully dispersing mutant would leave its own site without seeds (a vacant site, outside the model); against a non-dispersing resident every mutant with $v' \in (0, 1)$ invades, since it then secures $1 + pv' > 1$ sites, so non-dispersal is not evolutionarily stable for $p > 0$.

## Depends on

None.

## Proof depends on

- [An evolutionarily stable state is a Nash equilibrium](../../../../../Biology/population-dynamics/stability-of-evolutionarily-stable-states/is-nash-2.md)
- [Implicit function theorem](../../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The site-based model with dispersing and non-dispersing seeds and its infinite-propagule limit.
2. Invasion fitness of a mutant dispersal fraction in the mean-field limit.
3. First- and second-order conditions giving the unique ESS v* = 1/(2 - p).

## Sources

- [W. D. Hamilton and R. M. May, *Dispersal in stable habitats*, Nature 269 (1977), 578-581](https://doi.org/10.1038/269578a0)
