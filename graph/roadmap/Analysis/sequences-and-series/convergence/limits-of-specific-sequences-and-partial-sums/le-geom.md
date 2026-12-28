# Geometric upper bound from successive inequalities

Let $(a_k)_{k\ge 0}$ be a real sequence, let $c\ge 0$ be real and let
$n\ge 0$ be an integer. If $a_{k+1}\le c a_k$ for every integer
$0\le k<n$, then

$$a_n\le c^n a_0.$$

The terms need not be nonnegative. When $n=0$ the hypothesis on successive
terms is empty and $c^0=1$, even for $c=0$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`le_geom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecificLimits/Basic.lean#L249 "le_geom").
