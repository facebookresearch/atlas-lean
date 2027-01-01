# Prescribing the value of a complex primitive

Let $E$ be a complex normed vector space, $S\subseteq\mathbb C$ and $f:\mathbb C\to E$. Suppose there is a function $F:\mathbb C\to E$ with complex derivative $F'(z)=f(z)$ at every $z\in S$. Then for any $z_0\in\mathbb C$ and $y\in E$ there is a function $G:\mathbb C\to E$ such that

$$
G(z_0)=y,\qquad G'(z)=f(z)\quad(z\in S).
$$

Both derivatives are taken in the ambient plane, not just along $S$. The point $z_0$ need not belong to $S$. For $S=\varnothing$ only the prescribed value is required. The space $E$ may be zero and need not be complete.

## Sources

- Mathlib, [`Complex.IsExactOn.with_val_at`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/HasPrimitives.lean#L114-L123) (definition of a primitive on a set, statement and proof).
