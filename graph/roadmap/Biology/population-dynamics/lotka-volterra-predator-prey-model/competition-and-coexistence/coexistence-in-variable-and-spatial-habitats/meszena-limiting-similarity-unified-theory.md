# Meszena-Gyllenberg-Pasztor-Metz unified theory of competitive exclusion and limiting similarity

When species interact through finitely many regulating variables, the robustness of their coexistence is governed by determinants of impact and sensitivity vectors, and vanishes as species become similar.

Let $L$ species have per-capita growth rates $r_i(I, E)$ depending on a vector $I \in \mathbb{R}^L$ of regulating variables (resources, predators) set by the population densities and on external parameters $E$, smooth in both. At a coexistence equilibrium let $S_i = \partial r_i/\partial I$ be the sensitivity vectors and $I_j = \partial I/\partial n_j$ the impact vectors, and let $a_{ij} = -S_i \cdot I_j$.

**Theorem (Meszéna, Gyllenberg, Pásztor and Metz, 2006).** The set of external parameters allowing robust coexistence of all $L$ species near the equilibrium has, to linear order, a size proportional to $|\det(a_{ij})|$, which factorizes through the determinants of the sensitivity and impact matrices:

$$
\det(a_{ij}) = (-1)^L \det\bigl[S_1, \dots, S_L\bigr]\,\det\bigl[I_1, \dots, I_L\bigr],
$$

so coexistence is robust only if both determinants are bounded away from zero. As the traits of two species converge, their sensitivity (or impact) vectors become parallel, the determinant tends to zero, and the parameter range allowing coexistence shrinks to zero (limiting similarity). With more species than regulating variables, coexistence is never robust.

## Depends on

None.

## Proof depends on

- [Implicit function theorem](../../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)
- [Sard's theorem](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sard-s-theorem/sard-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Regulating variables, impact vectors and sensitivity vectors of species.
2. Linearization of the equilibrium conditions and the robustness measure via determinants.
3. Limiting similarity as vectors become parallel, and the exclusion principle as a corollary.

## Sources

- [G. Meszena, M. Gyllenberg, L. Pasztor and J. A. J. Metz, *Competitive exclusion and limiting similarity: a unified theory*, Theor. Popul. Biol. 69 (2006), 68-87](https://doi.org/10.1016/j.tpb.2005.07.001)
