# The reduced denominator of a rational sum divides the lcm of the denominators

For $q\in\mathbb Q$, let $\operatorname{den}(q)$ denote its positive denominator in lowest terms, with $\operatorname{den}(0)=1$. Let $S\subseteq J$ be finite, and let $q:J\to\mathbb Q$. Then

$$\operatorname{den}\!\left(\sum_{i\in S} q(i)\right)\ \Bigm|\ \operatorname{lcm}_{i\in S}\operatorname{den}(q(i)).$$

The sum may include negative or zero terms. This is a divisibility bound on the reduced denominator, not an assertion that the bound is attained.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Finset.Rat.den_sum_dvd_lcm_den](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GCDMonoid/FinsetLemmas.lean#L52 "Finset.Rat.den_sum_dvd_lcm_den").
