# The ordinals are well-ordered

Any two ordinals are comparable, and every nonempty collection of ordinals has a least element: the ordinals are well-ordered by their order. In Zermelo–Fraenkel set theory the ordinals form a proper class, and the statement is a schema: every formula satisfied by some ordinal is satisfied by a least one. Mathlib states the well-foundedness of the strict order on the type $\operatorname{Ordinal}_u$ of the ordinals of a universe $u$: classically, every nonempty set of ordinals of universe $u$ has a minimal element for $<$. With the linear order Mathlib puts on the ordinals, that minimal element is least.

## Sources

- Jonathan Pila, *B1.2 Set Theory*, lecture notes, Mathematical Institute, University of Oxford, Michaelmas Term 2022, §13, Theorem 13.1 (a formula satisfied by some ordinal is satisfied by a least ordinal). <https://courses.maths.ox.ac.uk/pluginfile.php/30839/mod_resource/content/1/SetTheoryMT22.pdf>
- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §10.6, Theorem 10.16 (transfinite induction, in the least-element form), Theorem 10.17 (trichotomy) and Corollary 10.18. <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the well-foundedness of the order on ordinals: `Ordinal.lt_wf`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Ordinal/Basic.lean#L464-L466.
