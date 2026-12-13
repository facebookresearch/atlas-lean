# Factors of a separable product satisfy a Bézout identity

Let $R$ be a commutative semiring with identity and let $f,g\in R[X]$. Suppose $fg$ is separable: there are $a,b\in R[X]$ with $a(fg)+b(fg)'=1$, where the prime denotes the formal derivative. Then $f$ and $g$ are coprime in the Bézout sense: there exist $u,v\in R[X]$ such that

$$uf+vg=1.$$

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.Separable.isCoprime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Separable.lean#L98 "Polynomial.Separable.isCoprime").
