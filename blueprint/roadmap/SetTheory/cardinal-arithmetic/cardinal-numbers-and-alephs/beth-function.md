# Beth function

The beth function iterates the power set along the ordinals: $\beth_0 = \aleph_0$, $\beth_{\alpha + 1} = 2^{\beth_\alpha}$, and $\beth_\lambda = \sup_{\alpha < \lambda} \beth_\alpha$ for a limit ordinal $\lambda$. Mathlib defines $\beth_o = \operatorname{preBeth}(\omega + o)$, where $\operatorname{preBeth}(o)$ is the supremum of the cardinals $2^{\operatorname{preBeth}(a)}$ for $a < o$, and proves the three equations above, $\beth_0 = \aleph_0$, $\beth_{o + 1} = 2^{\beth_o}$, and $\beth_o = \sup_{a < o} \beth_a$ for limit $o$, together with $\aleph_o \le \beth_o$ for every ordinal $o$. The generalized continuum hypothesis is the statement that $\beth_o = \aleph_o$ for every ordinal $o$.

## Sources

- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §15.4, Definition 15.17 (the ℶ sequence) and the statement of the generalized continuum hypothesis as ℵ_α = ℶ_α for all α. <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the beth function: `Cardinal.beth`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Cardinal/Aleph.lean#L682-L690.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for its definition from the pre-beth function: `Cardinal.preBeth`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Cardinal/Aleph.lean#L552-L560.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for its values and its comparison with the alephs: `Cardinal.beth_zero`, `Cardinal.beth_add_one`, `Cardinal.beth_limit` and `Cardinal.aleph_le_beth`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Cardinal/Aleph.lean#L715-L734.
