# Choosing cofactors with gcd one

Let $M$ be a commutative monoid with zero and normalized gcds. Assume multiplication by every nonzero element of $M$ is injective. Suppose $S$ is a **nonempty** finite subset of $J$. Given $f:J\to M$, put $d=\gcd_{i\in S}f(i)$. There exists a function $g:J\to M$ such that

$$f(i)=d\,g(i)\quad(i\in S),\qquad \gcd_{i\in S}g(i)=1.$$

None of the entries is required to be nonzero. The assertion chooses cofactors; it does not assume a division operation or impose a condition on $g$ outside $S$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Finset.extract_gcd](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GCDMonoid/Finset.lean#L243 "Finset.extract_gcd").
