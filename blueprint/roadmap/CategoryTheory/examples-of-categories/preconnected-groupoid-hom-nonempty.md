# In a preconnected groupoid any two objects are joined by a morphism

Let $\mathsf{G}$ be a preconnected groupoid: for every functor $F$ from $\mathsf{G}$ to a discrete category and every object $j$ of $\mathsf{G}$, $F$ is naturally isomorphic to the constant functor at $F(j)$. This condition is vacuous when $\mathsf{G}$ is empty. Then for any objects $x$ and $y$ of $\mathsf{G}$ there is a morphism $x \to y$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`CategoryTheory.nonempty_hom_of_preconnected_groupoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/IsConnected.lean#L491 "CategoryTheory.nonempty_hom_of_preconnected_groupoid"), with the hypothesis [`CategoryTheory.IsPreconnected`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/IsConnected.lean#L61 "CategoryTheory.IsPreconnected").
