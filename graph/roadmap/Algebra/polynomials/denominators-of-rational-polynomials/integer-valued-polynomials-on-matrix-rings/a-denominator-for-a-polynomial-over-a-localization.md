# A denominator for a polynomial over a localization

Let $R$ be a commutative ring with identity, $M$ a multiplicative submonoid of $R$, and $S$ a commutative $R$-algebra that is a localization at $M$. Write $i:R\to S$ for the structure map. For $f\in S[X]$, let $N_M(f)\in R[X]$ be the polynomial chosen in clearing its denominators: the polynomial component of a chosen pair $(b,g)$ with $b\in M$, $i_*(g)=i(b)f$ and $\operatorname{supp}(g)\subseteq\operatorname{supp}(f)$. Here $i_*$ applies $i$ to coefficients and the support consists of the indices with nonzero coefficient.

For this choice of numerator, there exists $d\in M$ with

$$
i_*\bigl(N_M(f)\bigr)=i(d)f.
$$

The statement includes $f=0$ and does not require $0\notin M$.

## Sources

- Mathlib, [`IsLocalization.integerNormalization_spec`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Integral.lean#L53-L56 "IsLocalization.integerNormalization_spec"). For the conventions in the statement: [`IsLocalization.integerNormalization`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Integral.lean#L50-L51 "IsLocalization.integerNormalization"), [`IsLocalization.integerNormalization_support`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Integral.lean#L58-L60 "IsLocalization.integerNormalization_support"), [`Polynomial.support`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Basic.lean#L274 "Polynomial.support"), [`IsLocalization`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Defs.lean#L102 "IsLocalization").
