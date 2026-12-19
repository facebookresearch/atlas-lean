# Transport of the roots of a split polynomial

Let $F$ be a field, $S$ an integral domain and $i:F\to S$ a unital ring homomorphism. Suppose $p\in F[X]$ is a product of constants and monic linear factors. Write $i_*p$ for the result of applying $i$ to its coefficients. Then

$$
\operatorname{roots}(i_*p)=\operatorname{map}(i,\operatorname{roots}(p)).
$$

The two root multisets are taken in $S$ and $F$, respectively. The map applies $i$ to every occurrence, retaining multiplicities. The root multiset of the zero polynomial is empty.

## Sources

- Mathlib, [`Polynomial.Splits.roots_map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L543-L545 "Polynomial.Splits.roots_map"). For the conventions in the statement: [`Polynomial.Splits`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L36 "Polynomial.Splits"), [`Polynomial.roots`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L55-L58 "Polynomial.roots"), [`Polynomial.count_roots`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L96-L100 "Polynomial.count_roots"), [`Multiset.map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Multiset/MapFold.lean#L45-L46 "Multiset.map").
