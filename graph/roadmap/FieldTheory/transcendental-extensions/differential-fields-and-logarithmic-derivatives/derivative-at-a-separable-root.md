# The formal derivative is nonzero at a root of a separable polynomial

Let $R$ and $S$ be commutative semirings with identity. Suppose $S$ is an $R$-algebra and $0\ne 1$ in $S$. Let $p\in R[X]$ be separable: there are $u,v\in R[X]$ with $up+vp'=1$, where $p'$ is the formal derivative of $p$.

For every $x\in S$, evaluating the coefficients by the structure map $R\to S$,

$$
p(x)=0 \quad\Longrightarrow\quad p'(x)\ne 0.
$$

## Sources

- Pinned Mathlib: [Polynomial.Separable.aeval_derivative_ne_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Separable.lean#L141 "Polynomial.Separable.aeval_derivative_ne_zero") and the [Bézout form of separability](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Separable.lean#L47 "Polynomial.separable_def'").
