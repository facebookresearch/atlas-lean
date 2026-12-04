# Opposite short complexes reverse the object order

For a category $C$ with zero morphisms, the native opposite functor takes $A\xrightarrow fB\xrightarrow gQ$ to $Q^{op}\xrightarrow{g^{op}}B^{op}\xrightarrow{f^{op}}A^{op}$. A short-complex morphism reverses direction and exchanges its first and third components.

## Sources

- [Checked native definition and complete guards](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ShortComplex/Basic.lean#L285), `CategoryTheory.ShortComplex.opFunctor`.
