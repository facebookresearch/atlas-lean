# Multiplicative Mahler measure as a root product

For a complex polynomial $P$, let $a$ be its leading coefficient and let $Z$ be its multiset of complex roots, counting multiplicities. For $P\ne0$, the multiplicative Mahler measure $M(P)$ is the exponential of the mean of $\log|P|$ on the unit circle, using normalized angular measure. Set $M(0)=0$. Then

$$
M(P)=|a|\prod_{z\in Z}\max\{1,|z|\}.
$$

For a nonzero constant the product is empty and equals one. For the zero polynomial the leading coefficient is zero and the root multiset is taken to be empty.

## Sources

- Mathlib: [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Polynomial/MahlerMeasure.lean#L226 "Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots"), with `Polynomial.mahlerMeasure` and its nonzero case at lines 81–86.
