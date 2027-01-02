# Powers of one term in a monoid algebra

Let $R$ be a semiring with identity and $M$ a monoid. In the monoid algebra
$R[M]$ of finite formal sums, write $a[m]$ for the term with coefficient $a\in R$
at $m\in M$ and zero elsewhere. Multiplication of terms is given by
$(a[m])(b[u])=(ab)[mu]$ for $b\in R$ and $u\in M$.

For every integer $n\ge0$,

$$
(a[m])^n=a^n[m^n].
$$

For $n=0$ both sides are the identity $1_R[1_M]$, even if $a=0$. Neither
$R$ nor $M$ is required to be commutative.

## Sources

- Mathlib, [`MonoidAlgebra.single_pow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/Defs.lean#L729-L738).
