# Multiplying relatively prime divisors

Let $M$ be a commutative monoid in which divisors split across products:
whenever $a\mid bc$, there are $u,v\in M$ with $a=uv$, $u\mid b$ and $v\mid c$.
Let $x,y,z\in M$ and suppose every common divisor of $x$ and $y$ is a unit.
Then

$$
x\mid z\quad\text{and}\quad y\mid z\quad\Longrightarrow\quad xy\mid z.
$$

The hypothesis on the monoid does not require a choice of gcd representatives.

## Sources

- Mathlib, [`IsRelPrime.mul_dvd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Divisibility/Units.lean#L241-L265).
