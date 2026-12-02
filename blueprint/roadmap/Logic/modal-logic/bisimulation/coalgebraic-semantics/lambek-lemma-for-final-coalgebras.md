# Lambek's lemma for final coalgebras

The transition structure of a final coalgebra is an isomorphism, so a final coalgebra, when it exists, is a fixed point of its functor.

Let $\mathcal{C}$ be a category and $F \colon \mathcal{C} \to \mathcal{C}$ a functor. An *$F$-coalgebra* is an object $V$ of $\mathcal{C}$ with a morphism $\mathrm{str} \colon V \to F V$, and a morphism of $F$-coalgebras $(V_0, \mathrm{str}_0) \to (V_1, \mathrm{str}_1)$ is a morphism $f \colon V_0 \to V_1$ of $\mathcal{C}$ with $F f \circ \mathrm{str}_0 = \mathrm{str}_1 \circ f$. With these morphisms the $F$-coalgebras form a category.

**Theorem (Lambek).** If an $F$-coalgebra $(V, \mathrm{str})$ is terminal in the category of $F$-coalgebras, then $\mathrm{str} \colon V \to F V$ is an isomorphism in $\mathcal{C}$.

The inverse is obtained from terminality applied to the coalgebra $(F V, F\,\mathrm{str})$: the unique morphism $h \colon F V \to V$ composed with $\mathrm{str}$ is an endomorphism of the terminal coalgebra, hence the identity, and $\mathrm{str} \circ h$ is then the identity of $F V$ as well. For $\mathcal{C}$ the category of sets, a terminal coalgebra is a [final coalgebra](coalgebra-of-a-set-endofunctor.md), one with exactly one coalgebra morphism into it from every coalgebra, and the theorem says that its transition structure is a bijection.

## Sources

- J. J. M. M. Rutten, "Universal coalgebra: a theory of systems", *Theoretical Computer Science* 249(1), 2000, 3–80, [doi:10.1016/S0304-3975(00)00056-6](https://doi.org/10.1016/S0304-3975%2800%2900056-6); read in the report version CWI CS-R9652 ([open copy](https://ir.cwi.nl/pub/4802)), whose numbering is cited here: Section 9, Theorem 9.1 (the transition structure of a final system is an isomorphism, credited to Lambek) and its proof.
- Mathlib, `CategoryTheory.Endofunctor.Coalgebra.Terminal.str_isIso` in `Mathlib/CategoryTheory/Endofunctor/Algebra.lean`, at revision fc4f59e5, <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Endofunctor/Algebra.lean#L423-L425>, with the inverse `CategoryTheory.Endofunctor.Coalgebra.Terminal.strInv` and the coalgebras `CategoryTheory.Endofunctor.Coalgebra` and their morphisms `CategoryTheory.Endofunctor.Coalgebra.Hom` in the same file.
