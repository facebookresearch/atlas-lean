# Strict positivity and the square root

Let $A$ be a unital real algebra with an involution $x \mapsto x^*$ and a partial order in which $x \le y$ exactly
when $y-x$ is a finite sum of terms $z^*z$. Give $A$ a Hausdorff topology in which addition and negation are
continuous and multiplication is separately continuous. Suppose that the self-adjoint elements admit a continuous
functional calculus for real-valued functions and that the real spectrum of each nonnegative element lies in
$[0,\infty)$.

Call an element **strictly positive** if it is nonnegative and invertible. For any $a \in A$, write $s$ for its
[square root by the continuous functional calculus](sqrt.md), taken to be zero if $a$ is not nonnegative. Then

$$a \text{ is strictly positive} \quad\Longleftrightarrow\quad s \text{ is strictly positive and } a=s^2.$$

## Sources

- The Mathlib Community, *Mathlib*, [`CStarAlgebra.isStrictlyPositive_iff_isStrictlyPositive_sqrt_and_eq_sqrt_mul_sqrt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Rpow/Basic.lean#L838).
