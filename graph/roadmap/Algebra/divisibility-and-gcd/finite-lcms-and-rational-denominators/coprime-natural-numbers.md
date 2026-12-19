# The lcm of pairwise coprime natural numbers is their product

Let $f:J\to\mathbb N$ be a family of natural numbers and $S\subseteq J$ a finite set. Suppose $\gcd(f(i),f(j))=1$ for every pair of distinct indices $i,j\in S$. Then

$$\operatorname{lcm}_{i\in S} f(i)=\prod_{i\in S} f(i).$$

This is equality of natural numbers. The hypothesis tests each pair of distinct indices; it is not merely a condition on the gcd of the entire family.

## Sources

- The pairwise relatively prime integer case, with the absolute value of the product, is posed as an exercise in Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2, §1.3, Exercise 1.24, p. 12. The empty-family convention is not part of this credit.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Finset.lcm_eq_prod](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GCDMonoid/FinsetLemmas.lean#L37 "Finset.lcm_eq_prod").
