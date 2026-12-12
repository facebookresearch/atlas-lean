# Dividing the entries of a finite family by their gcd

Let $M$ be a commutative monoid with zero and normalized gcds. Assume multiplication by every nonzero element of $M$ is injective. Suppose it also has a division operation satisfying $(ab)/b=a$ whenever $b\ne0$. Let $S\subseteq J$ be finite, and let $f:J\to M$ have at least one nonzero entry on $S$.

If $d=\gcd_{i\in S}f(i)$, then dividing each selected entry by $d$ gives

$$\gcd_{j\in S}\bigl(f(j)/d\bigr)=1.$$

The gcd is taken over the whole family of quotients. The statement does not assert that every pair of quotients is relatively prime.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2, §1.3, p. 12, opening paragraph on rational numbers, for the two-integer case with nonzero denominator.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Finset.gcd_div_eq_one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GCDMonoid/Finset.lean#L259 "Finset.gcd_div_eq_one").
