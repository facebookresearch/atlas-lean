# When every cofactor family has gcd one

Let $M$ be a commutative monoid with zero and normalized gcds. Assume multiplication by every nonzero element of $M$ is injective. Let $S\subseteq J$ be finite, and let $f,g:J\to M$. Write $d=\gcd_{i\in S}f(i)$. Suppose there is an index $i\in S$ with $f(i)\ne0$. If $f(j)=d\,g(j)$ for every $j\in S$, then

$$\gcd_{j\in S}g(j)=1.$$

Here $g$ is any family satisfying the factorization on $S$, not a family chosen by an algorithm. The nonzero condition asks for one entry of $f$, not for every entry.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Finset.extract_gcd'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GCDMonoid/Finset.lean#L235 "Finset.extract_gcd'").
