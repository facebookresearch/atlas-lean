# Mapped roots are contained in the target root multiset

Let $f:A\to B$ be a unital homomorphism of commutative integral domains, and let $p\in A[X]$ have nonzero image $p_f\in B[X]$. Write $Z_A(p)$ for the multiset of roots in $A$, counted with their multiplicities. Then

$$f_*Z_A(p)\ \le\ Z_B(p_f).$$

On the left, $f$ is applied to each entry, retaining all repetitions. The inequality is multiset inclusion: every element of $B$ occurs on the right at least as often as on the left. It need not be an equality, and $f$ is not assumed injective.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.map_roots_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L967 "Polynomial.map_roots_le").
