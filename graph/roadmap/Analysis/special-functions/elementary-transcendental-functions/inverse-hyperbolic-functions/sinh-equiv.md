# The real hyperbolic sine and its inverse

The [real hyperbolic sine](../exponentials-logarithms-and-powers/real-and-complex-exponential-functions/real-hyperbolic-sine.md)
$x\mapsto\sinh x$ is a bijection of $\mathbb R$ with itself. Its inverse is
$y\mapsto\operatorname{arsinh}y$, the [real inverse hyperbolic sine](arsinh.md).
In other words, for all real $x$ and $y$,

$$
\operatorname{arsinh}(\sinh x)=x,\qquad \sinh(\operatorname{arsinh}y)=y.
$$

## Sources

- Mathlib, [`Real.sinhEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Arsinh.lean#L99-L105), with inverse laws `Real.arsinh_sinh` and `Real.sinh_arsinh`; [`Real.sinh_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L749-L750) gives the exponential formula.
