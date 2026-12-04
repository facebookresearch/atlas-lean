# Tensor compatibility with preadditive morphisms

For an ordinary category with both a preadditive structure and a monoidal structure, tensor compatibility asserts that left and right whiskering preserve zero morphisms and sums. For every object $X$ and parallel morphisms $f,g$,

$$
1_X\otimes0=0,\quad0\otimes1_X=0,\quad
1_X\otimes(f+g)=1_X\otimes f+1_X\otimes g,\quad
(f+g)\otimes1_X=f\otimes1_X+g\otimes1_X.
$$


It is a property of the given structures; symmetry and existence of finite biproducts are additional data.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [CategoryTheory.MonoidalPreadditive](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Preadditive.lean), the named declaration and its defining fields or comparison construction.
