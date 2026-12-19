# Splitting a nonzero-radicand binomial also splits the roots of unity

Let $i:F\to E$ be a field homomorphism, $n$ a nonnegative integer, and $a\in F$ nonzero. If $X^n-i(a)$ splits over $E$, then $X^n-1$ splits over $E$. The assertion does not require the roots to be distinct. For $n=0$ the conclusion uses the convention that the zero polynomial splits.

## Sources

- David R. Wilkins, *Introduction to Galois Theory*, Course 311, Part IV, Hilary Term 2006, <https://www.maths.tcd.ie/~dwilkins/Courses/311/311Galois.pdf>, Lemma 4.50, p. 40, proof for nonzero radicand: the ratios of roots give the roots of unity in characteristic zero for a prime exponent. The pinned result covers every natural exponent and any field homomorphism.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [splits_X_pow_sub_one_of_X_pow_sub_C](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/AbelRuffini.lean#L139 "splits_X_pow_sub_one_of_X_pow_sub_C").
