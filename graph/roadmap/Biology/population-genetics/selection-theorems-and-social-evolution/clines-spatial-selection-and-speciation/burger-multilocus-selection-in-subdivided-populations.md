# Bürger's multilocus selection in subdivided populations (generalised Levene model)

For multilocus selection in subdivided populations, Bürger proved that if migration is weak or strong relative to selection and recombination, every trajectory converges to an equilibrium, by perturbation from limiting systems that have a strict Lyapunov function and only hyperbolic equilibria.

Let $L$ multiallelic loci undergo viability selection, recombination and migration among $\Gamma$ demes connected by an irreducible migration matrix, with migration scaled by $\epsilon > 0$ (weak) or $1/\epsilon$ (strong). Assume that the limiting system (independent demes, resp. the panmictic system with averaged fitnesses) has finitely many equilibria, all hyperbolic, and a strict Lyapunov function, a continuous function that strictly increases along every non-stationary trajectory, as holds for example under weak epistasis or loose linkage.

**Theorem (Bürger, 2009).** Under the hypotheses above, there is $\epsilon_0 > 0$ such that for every $\epsilon \in (0, \epsilon_0)$ each equilibrium of the limiting system perturbs to a unique nearby equilibrium of the same stability, there are no other equilibria, and

$$
\text{every trajectory converges to an equilibrium}.
$$

The strict Lyapunov function excludes heteroclinic cycles in the limiting system, which together with hyperbolicity makes the structure robust under perturbation; convergence of each trajectory of the limiting system alone would not suffice.

## Depends on

- [Geometric-mean fitness is a Lyapunov function of the Levene model](../../selection-migration-and-transmission/multiallelic-levene-model/geometric-mean-fitness-lyapunov-function-of-the-levene-model.md)

## Proof depends on

- [Geometric-mean fitness is a Lyapunov function of the Levene model](../../selection-migration-and-transmission/multiallelic-levene-model/geometric-mean-fitness-lyapunov-function-of-the-levene-model.md)
- [LaSalle's invariance principle](../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multilocus migration–selection–recombination model and its weak- and strong-migration limits.
2. Strict Lyapunov function and hyperbolic equilibria of the limiting system.
3. Persistence of the equilibrium structure and global convergence under perturbation.

## Sources

- [R. Bürger, *Multilocus selection in subdivided populations I. Convergence properties for weak or strong migration*, J. Math. Biol. 58 (2009), 939–978](https://doi.org/10.1007/s00285-008-0236-5)
