# Hofbauer's Lyapunov function for the selection–mutation equation

For diploid selection with parent-independent mutation in continuous time, Hofbauer showed that adding a mutation entropy term to mean fitness gives a strict Lyapunov function, so every trajectory converges to the set of equilibria; the equilibrium is unique and globally stable when the fitness matrix is negative semidefinite on the simplex directions.

Let a diploid locus have $n$ alleles with symmetric fitness matrix $W$, let mutation be parent-independent with rates $\mu_i > 0$ (any allele mutates to $A_i$ at rate $\mu_i$), and let $p$ in the open simplex evolve by $\dot p_i = p_i\big((Wp)_i - p^{\mathsf T}Wp\big) + \mu_i - p_i\sum_j\mu_j$.

**Theorem (Hofbauer, 1985).** Under the hypotheses above, the function

$$
V(p) = \tfrac12\,p^{\mathsf T}Wp + \sum_{i=1}^n\mu_i\log p_i
$$

increases strictly along every non-stationary trajectory, because the vector field is the gradient of $V$ in the Shahshahani metric; hence every trajectory converges to the set of equilibria, which are the critical points of $V$ in the open simplex. If moreover $W$ is negative semidefinite on $\{v : \sum v_i = 0\}$, then $V$ is strictly concave there, has a unique critical point, and this equilibrium attracts every trajectory. Without such a condition uniqueness can fail: for $W = I$ with two alleles and $\mu_1 = \mu_2 \in (0, 1/4)$ there are three equilibria.

## Depends on

None.

## Proof depends on

- [LaSalle's invariance principle](../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Selection–mutation equation with parent-independent mutation.
2. Shahshahani gradient structure and the Lyapunov function $V$.
3. Convergence to equilibria, uniqueness under negative semidefiniteness, and the two-allele counterexample.

## Sources

- [J. Hofbauer, *The selection mutation equation*, J. Math. Biol. 23 (1985), 41–53](https://doi.org/10.1007/bf00276557)
