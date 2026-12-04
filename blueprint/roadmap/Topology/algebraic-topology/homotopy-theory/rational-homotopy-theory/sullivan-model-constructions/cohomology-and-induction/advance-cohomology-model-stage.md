# Advancing a minimal-model stage

Every stage μ_n:M_n→A extends to a stage μ_{n+1}:M_{n+1}→A by positive generators of degree n+1. First add closed generators for the cokernel in degree n+1; then kill the kernel in degree n+2, repeating the latter step if necessary and taking its union. The resulting differentials are decomposable and use earlier generators.

## Proof sketch

Closed additions make degree n+1 cohomology surjective while preserving its injection. Independent kernel classes are killed by degree n+1 generators and do not change the achieved cohomology. Repeated killing gives the next injection. The old algebra has no generator of degree n+2, so each prescribed differential is decomposable by its degree; the ordered union remains minimal.

## Depends on

- [Stages of an ordinary-coefficient model](cohomology-model-stage.md)

## Proof depends on

- [Adding classes in a prescribed degree](closed-generator-extension-cohomology.md)
- [Repeated kernel killing gives injectivity](repeated-kernel-killing.md)
- [Degree bounds force decomposability](decomposable-degree-bound.md)
- [Minimality of ordered stage unions](minimality-of-stage-union.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331. — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), §5, complete degree-by-degree construction, p. 289.
