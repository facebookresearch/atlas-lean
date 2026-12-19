# The multiset of roots in a separable extension

Let $L/K$ be a separable field extension. Let $c$ be a conjugate-root class, with its carrier in $L$ given as a finite set, and let $m_c\in K[X]$ be its common minimal polynomial. After passing to $L[X]$, the multiset of roots of $m_c$ in $L$, counting multiplicities, equals the multiset containing each member of the carrier of $c$ exactly once. There is no assumption that $m_c$ splits over $L$: the statement counts only roots that belong to $L$.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Remark 3.14, p. 39 (Galois as defined in 3.9, p. 37), for the distinct roots in a finite Galois field extension. The pinned multiset statement does not require a normal extension.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [ConjRootClass.aroots_minpoly_eq_carrier_val](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/ConjRootClass.lean#L186 "ConjRootClass.aroots_minpoly_eq_carrier_val").
