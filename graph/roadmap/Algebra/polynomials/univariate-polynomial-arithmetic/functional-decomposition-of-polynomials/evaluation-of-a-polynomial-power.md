# Evaluation of a polynomial power

Let $R$ be a commutative semiring, $p\in R[X]$ a polynomial in one variable, $x\in R$ and $n$ a nonnegative integer. Write $\operatorname{ev}_x$ for evaluation at $x$. Then

$$
\operatorname{ev}_x(p^n)=\bigl(\operatorname{ev}_x(p)\bigr)^n.
$$

Here $p^n$ is a power under polynomial multiplication, not repeated composition. The exponent $n=0$ is allowed, with every zeroth power equal to $1$, including $0^0$. No nonzero or degree hypothesis is imposed on $p$.

## Sources

- Mathlib, [`Polynomial.eval_pow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L621-L622) in `Mathlib.Algebra.Polynomial.Eval.Defs`.
