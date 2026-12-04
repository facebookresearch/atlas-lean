# Opposite complexes reverse their differentials

For a category $C$ with zero morphisms and a complex shape $c$, the native functor $(\mathrm{Complex}_c(C))^{op}\to\mathrm{Complex}_{c^{symm}}(C^{op})$ takes $K_i$ to $K_i^{op}$ and $d_{ji}$ to its opposite $d_{ji}^{op}$. For nonnegative chains the symmetric shape is the nonnegative cochain shape. Maps reverse direction componentwise.

## Sources

- [Checked native definition and complete guards](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Opposite.lean#L112), `HomologicalComplex.opFunctor`.
