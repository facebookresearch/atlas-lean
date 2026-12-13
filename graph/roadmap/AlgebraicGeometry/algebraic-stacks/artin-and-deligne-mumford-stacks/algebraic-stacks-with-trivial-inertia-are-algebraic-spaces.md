# Algebraic stacks with trivial inertia are algebraic spaces

An algebraic stack $\mathcal{X}$ over a scheme $S$ is representable by an algebraic space if and only if it is a stack in setoids, equivalently if and only if the canonical projection from its inertia stack $\mathcal{I}_{\mathcal{X}} \to \mathcal{X}$ is an equivalence.

Let $S$ be a scheme contained in $\mathrm{Sch}_{\mathrm{fppf}}$, and let $\mathcal{X}$ be an algebraic stack over $S$. Recall that a stack in groupoids is a **stack in setoids** if every object in every fiber category $\mathcal{X}_U$ has trivial automorphism group ($\operatorname{Aut}_{\mathcal{X}_U}(x) = \{\mathrm{id}_x\}$).

**Theorem.** The following conditions on an algebraic stack $\mathcal{X}$ over $S$ are equivalent:

1. $\mathcal{X}$ is a stack in setoids (every object has no nontrivial automorphisms);
2. the canonical $1$-morphism $\mathcal{I}_{\mathcal{X}} \to \mathcal{X}$ from the inertia stack is an equivalence; and
3. $\mathcal{X}$ is representable by an algebraic space over $S$.

Thus algebraic spaces are precisely the algebraic stacks with trivial stabilizer groups, embedding the category of algebraic spaces fully faithfully into the $2$-category of algebraic stacks.

## Depends on

- [Inertia stack and relative inertia of an algebraic stack](inertia-stack-of-an-algebraic-stack.md)
- [Algebraic space as an fppf sheaf with étale presentation](../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)

## Proof depends on

- [Inertia stack and relative inertia of an algebraic stack](inertia-stack-of-an-algebraic-stack.md)
- [Artin's representability theorem for fppf groupoids](artin-representability-of-fppf-groupoids.md)
- [Étale-local representability bootstrap for algebraic spaces](../algebraic-spaces/etale-local-representability-bootstrap-for-algebraic-spaces.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Proposition ([Tag 04SZ](https://stacks.math.columbia.edu/tag/04SZ)) and Lemma ([Tag 045H](https://stacks.math.columbia.edu/tag/045H)).
- G. Laumon and L. Moret-Bailly, [*Champs algébriques*](https://doi.org/10.1007/978-3-540-24899-6), Ergebnisse der Math. 39, Springer, 2000, Corollary 8.1.1.
