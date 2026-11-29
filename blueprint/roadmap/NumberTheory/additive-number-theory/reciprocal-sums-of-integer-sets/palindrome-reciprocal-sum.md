# Reciprocal sum of palindromes in a fixed base

Fix an integer base $b\ge2$. Let $\mathcal P_b$ be the positive integers
whose usual base-$b$ digit expansion, with no leading zeros, is a palindrome.
Then

$$
\sum_{n\in\mathcal P_b}\frac1n<\infty.
$$

One-digit palindromes are included and $0$ is excluded. The base is fixed;
this does not claim convergence over integers palindromic in some base.

## Depends on

- [Harmonic sum of a set up to a bound](../reciprocal-lcm-sums-of-integer-sets/recip-sum-up-to.md).

## Proof depends on

- [Counting palindromes](../../digits-numeration/repdigits-reverse-multiples/palindromes-in-arithmetic-progressions/palindrome-count-closed-form.md).

## Expansion

Connect the palindrome predicate to digit reversal. Establish that the
number of $d$-digit palindromes is $(b-1)b^{\lceil d/2\rceil-1}$, and bound
the reciprocal contribution of that block using $n\ge b^{d-1}$.
Add the nonnegative regrouping by digit length and the geometric-series
majorant. Link these prerequisites before exposing the final theorem as a
proof task.

## Sources

- Phakhinkon Phunphayap and Prapanpong Pongsriiam, *Reciprocal Sum of
  Palindromes*, Journal of Integer Sequences 22 (2019), Article 19.8.6,
  §1 (definition and convergence): <https://arxiv.org/pdf/1803.00161>;
  journal version: <https://cs.uwaterloo.ca/journals/JIS/VOL22/Pongsriiam/pong32.html>.
