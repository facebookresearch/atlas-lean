# The factorial degrees descend from the factorial threshold to the least prime divisor

Fix an integer $n\geq2$ and write $R=\mathbb Z/n\mathbb Z$. Let $p$ be the least prime divisor of $n$. For $d\geq1$ put $s(d)=\min\{k\geq1:d\mid k!\}$. Form the distinct integers

$$s(\gcd(n,j!))\quad(j\geq1)\quad\text{that are at least }p.$$

In decreasing order write them $\beta_1,\ldots,\beta_t$. They start at $\beta_1=s(n)$ and end at $\beta_t=p$. For $1\leq i<t$ the next degree is

$$\beta_{i+1}=s\big(\gcd(n,(\beta_i-1)!)\big).$$

If there is only one degree there is no recursion step.

## Depends on

- [Least degree of a monic null polynomial](factorial-threshold.md)

## Proof depends on

- [Least degree of a monic null polynomial](factorial-threshold.md)

## Expansion

The recurrence uses the successive changes of the divisor $\gcd(n,j!)$ and the least factorial at which each such divisor occurs.

## Sources

- E. Specker, N. Hungerbühler and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, §2.2, p. 7, equation (4) and the recurrence immediately following it; equation (2), p. 3, for the factorial threshold.
