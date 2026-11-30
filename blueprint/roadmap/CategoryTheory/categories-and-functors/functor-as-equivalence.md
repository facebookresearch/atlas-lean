# A full, faithful and essentially surjective functor is an equivalence

Let $F \colon \mathsf{C} \to \mathsf{D}$ be a functor that is full, faithful and essentially surjective (every object of $\mathsf{D}$ is isomorphic to one of the form $F X$). Then $F$ is the forward functor of an equivalence of categories $\mathsf{C} \simeq \mathsf{D}$; its inverse is obtained by choosing, for each object $Y$ of $\mathsf{D}$, an object $X$ with $F X \cong Y$.

## Sources

- Emily Riehl, *Category Theory in Context*, Dover Publications, 2016, Theorem 1.5.9.
- Tom Leinster, *Basic Category Theory*, Cambridge University Press, 2014, Proposition 1.3.18.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`CategoryTheory.Functor.asEquivalence`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Equivalence.lean#L627 "CategoryTheory.Functor.asEquivalence"), where [`CategoryTheory.Functor.IsEquivalence`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Equivalence.lean#L590 "CategoryTheory.Functor.IsEquivalence") means faithful, full and essentially surjective.
