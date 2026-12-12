# A full source root count gives equality after mapping coefficients

Let $A$ and $B$ be commutative integral domains, $f:A\to B$ a unital homomorphism and $p\in A[X]$. Suppose its coefficientwise image $p_f$ is nonzero and the roots of $p$ in $A$, counted with multiplicity, number exactly $\deg p$. Then applying $f$ entry by entry to this root multiset gives the entire root multiset of $p_f$ in $B$, with multiplicities.

The nonzero-image assumption already excludes $p=0$, so its natural-number degree here is its ordinary degree. Nonzero constants with nonzero image are included. Neither monicity nor injectivity is required, and distinct roots of $p$ may have the same image.

## Related results

- [Splitting is preserved by mapping coefficients](https://github.com/facebookresearch/atlas-lean/blob/51e605a71694a8fcfac6d3c2d671fd3b9f623680/graph/roadmap/Algebra/zeros-of-polynomials/polynomials-splitting-into-linear-factors/coefficient-homomorphisms.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), p. 31, equation (4) and the following discussion, for transport of a complete factorization between splitting fields only. The pinned multiset comparison also allows noninjective maps of domains.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.roots_map_of_map_ne_zero_of_card_eq_natDegree](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L1025 "Polynomial.roots_map_of_map_ne_zero_of_card_eq_natDegree").
