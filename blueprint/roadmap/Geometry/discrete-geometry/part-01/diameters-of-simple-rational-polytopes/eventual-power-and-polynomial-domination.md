# Eventual power and polynomial domination

For a real-valued sequence $a_n$ on the positive integers, the following conditions are equivalent:

1. For every real exponent $q$, eventually $n^q \le a_n$.
2. For every real polynomial $p$, eventually $p(n) < a_n$.

Here $p(n)$ denotes evaluation at the real number $n$. Both conditions concern the same sequence; the eventual threshold may depend on $q$ or $p$.

## Depends on

- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

- [Real power with a natural exponent](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-nat-cast.md)

## Remarks

Assume the first condition and fix a real polynomial $p$. Choose a natural number $k$ such that $p$ has degree strictly less than the monomial $X^k$ (any positive $k$ works if $p=0$). The lower-degree polynomial is little-o of the monomial as the real argument tends to $+\infty$. In particular, for all sufficiently large positive integers $n$,

$$p(n) \le |p(n)| \le \tfrac12 n^k < n^k.$$

The first condition at exponent $k$ gives $n^k \le a_n$ eventually. Taking the larger of the two thresholds gives the strict inequality in the second condition.

Conversely, fix a real $q$ and choose a natural number $k$ with $q\le k$. Apply the second condition to $X^k$. For $n\ge1$, monotonicity in the exponent gives $n^q\le n^k$, where the real power at the natural exponent $k$ agrees with the natural power. Thus eventually $n^q\le n^k<a_n$.

## Sources

- Mathlib, [`Polynomial.isLittleO_atTop_of_degree_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Polynomial/Basic.lean#L79-L85).
- Mathlib, [`Real.rpow_le_rpow_of_exponent_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L617-L619) and [`Real.rpow_natCast`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L61).
