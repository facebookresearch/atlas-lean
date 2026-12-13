# A product of monic linear factors over a field is separable exactly when its roots are distinct

Let $K$ be a field, $I$ a finite index set, and $a:I\to K$. Put $P(X)=\prod_{i\in I}(X-a(i))$. Then $P$ is separable if and only if $a$ is injective: whenever $a(i)=a(j)$ one must have $i=j$. Thus the criterion counts occurrences in the indexed family, not just the set of root values.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.separable_prod_X_sub_C_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Separable.lean#L326 "Polynomial.separable_prod_X_sub_C_iff").
