# Fréchet derivative under a constant scalar action

Let $K$ be a nontrivially normed field and let $E,F$ be normed $K$-vector spaces. Suppose a monoid $R$ acts on $F$ by continuous additive endomorphisms that commute with multiplication by scalars in $K$. If $f:E\to F$ has Fréchet derivative $A$ at $x\in E$, then for every $c\in R$ the function $y\mapsto c\cdot f(y)$ has Fréchet derivative $v\mapsto c\cdot A(v)$ at $x$.

## Sources

- [Mathlib, `HasFDerivAt.const_smul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Add.lean#L65-L67), for the stated formulation.
- Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Proposition 8.3.6, p. 37, for multiplication by a fixed real scalar in the Euclidean case.
