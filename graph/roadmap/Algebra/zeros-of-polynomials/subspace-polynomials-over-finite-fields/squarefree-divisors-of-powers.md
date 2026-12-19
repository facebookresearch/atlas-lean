# Squarefree divisors of positive powers

Let $R$ be a commutative monoid with zero in which every divisor $a$ of a product $bc$ can be written as $a=a_1a_2$ with $a_1\mid b$ and $a_2\mid c$. Suppose $x\in R$ is squarefree, meaning that every $z\in R$ with $z^2\mid x$ is a unit. For any $y\in R$ and any integer $n\ge1$,

$$
x\mid y^n\quad\Longleftrightarrow\quad x\mid y.
$$

## Sources

- Mathlib: [Squarefree.dvd_pow_iff_dvd](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Squarefree/Basic.lean#L164 "Squarefree.dvd_pow_iff_dvd"), with `Squarefree` at lines 42–43 and the decomposition condition in [the divisibility definitions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Divisibility/Basic.lean#L94-L101).
