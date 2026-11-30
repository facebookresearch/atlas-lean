# Burali-Forti paradox: the ordinals form no set

There is no set of all ordinals: such a set would be a transitive set of ordinals, hence an ordinal, and so a member of itself. Mathlib states the type-theoretic analogue: for universes $u$ and $v$, the type $\operatorname{Ordinal}_{\max(u, v)}$ of the ordinals of universe $\max(u, v)$ is not $u$-small, that is, it is not in bijection with any type of universe $u$. Taking $v = u$, the ordinals of universe $u$, which form a type of universe $u + 1$, are not in bijection with any type of universe $u$.

## Sources

- Jonathan Pila, *B1.2 Set Theory*, lecture notes, Mathematical Institute, University of Oxford, Michaelmas Term 2022, §16, Theorem 16.7 (there is no set of all ordinal numbers) and the remark after it. <https://courses.maths.ox.ac.uk/pluginfile.php/30839/mod_resource/content/1/SetTheoryMT22.pdf>
- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §10.6, Theorem 10.20 (Burali-Forti Paradox). <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the type of ordinals of a universe not being small for it: `not_small_ordinal`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Ordinal/Family.lean#L216-L219.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for small types as those in bijection with a type of a given universe: `Small`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Small/Defs.lean#L38-L41.
