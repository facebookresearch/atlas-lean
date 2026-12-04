# Monoids

A monoid is a set $M$ with associative multiplication and a two-sided identity element $1$. Its operations satisfy the following equations.

$$
(ab)c=a(bc),\qquad 1a=a=a1
$$


for all $a,b,c\in M$. Natural powers satisfy $a^0=1$ and $a^{n+1}=a^n a$ for every $n\in\mathbb N$; these equations determine the powers from multiplication and the identity.

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean), Monoid, lines 385–396, including the natural-power fields and equations.
