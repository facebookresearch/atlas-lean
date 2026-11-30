# A countable union of countable sets is countable

Let $\mathcal{S}$ be a countable set of sets. Then the union $\bigcup \mathcal{S}$ is countable if and only if every member of $\mathcal{S}$ is countable. In particular, the union of countably many countable sets is countable. The implication from left to right holds because every member of $\mathcal{S}$ is a subset of the union. The implication from right to left uses the axiom of choice, in its countable form, to choose an enumeration of each member; it is not a theorem of Zermelo–Fraenkel set theory without choice. Mathlib states it for subsets of a type $\alpha$: if $\mathcal{S}$ is a countable set of subsets of $\alpha$, then $\bigcup \mathcal{S}$ is countable if and only if every $a \in \mathcal{S}$ is countable.

## Sources

- Jonathan Pila, *B1.2 Set Theory*, lecture notes, Mathematical Institute, University of Oxford, Michaelmas Term 2022, §16, Corollary 16.11 (a countable union of countable sets is countable). <https://courses.maths.ox.ac.uk/pluginfile.php/30839/mod_resource/content/1/SetTheoryMT22.pdf>
- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §16.5, Theorem 16.11 (in Z⁻ with countable choice) and the remark after it, citing Feferman and Levy (1963) for the failure of the result in ZF without choice. <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the countability of a union of a countable family of sets: `Set.Countable.sUnion_iff`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Countable.lean#L228-L229.
