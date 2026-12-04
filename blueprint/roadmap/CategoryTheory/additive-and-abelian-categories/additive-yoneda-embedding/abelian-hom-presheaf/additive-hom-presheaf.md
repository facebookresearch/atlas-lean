# The additive Hom presheaf

For a preadditive category $C$ with morphisms in universe $v$, the native bifunctor sends $G\in C$ to $C^{op}\to\mathrm{Ab}_v$, $A\mapsto\operatorname{Hom}_C(A,G)$ with pointwise addition. Source maps act by precomposition and coefficient maps by postcomposition, with their naturality square.

## Sources

- [Checked native definition and complete guards](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Preadditive/Yoneda/Basic.lean#L56), `CategoryTheory.preadditiveYoneda`.
