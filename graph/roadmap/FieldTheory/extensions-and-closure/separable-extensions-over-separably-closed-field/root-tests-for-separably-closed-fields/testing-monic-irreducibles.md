# Testing separable closedness on monic irreducibles

Let $k$ be a field. Suppose that for every monic, irreducible, separable polynomial $f\in k[X]$ there is an $x\in k$ with $f(x)=0$. Then $k$ is separably closed: every separable polynomial over $k$ splits over $k$. The hypothesis asks for just one root of each polynomial in the test family, not for a factorization into linear factors.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsSepClosed.of_exists_root](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsSepClosed.lean#L174 "IsSepClosed.of_exists_root").
