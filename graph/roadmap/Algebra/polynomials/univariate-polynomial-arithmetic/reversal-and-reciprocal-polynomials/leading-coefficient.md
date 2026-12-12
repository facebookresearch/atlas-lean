# The leading coefficient after reversal

Let $f$ be a polynomial over a unital semiring $R$. Its trailing coefficient is the coefficient at the least exponent occurring in $f$ when $f\ne0$; for $f=0$ it is $0$. Then

$$\operatorname{lc}(\operatorname{rev}(f))=\operatorname{tc}(f),$$

where $\operatorname{lc}$ and $\operatorname{tc}$ denote the leading and trailing coefficients, respectively, and $\operatorname{lc}(0)=0$. The trailing coefficient need not be the constant coefficient.

## Sources

- Zhengjun Cao and Hanyue Cao, [*Note on fast division algorithm for polynomials using Newton iteration*](https://arxiv.org/pdf/1112.4014v1), arXiv:1112.4014v1 (2011), §2, p. 2, definition of degree-indexed reversal after (1), for the reversed coefficient list over a commutative ring.
- Jayadev Acharya, Hirakendu Das, Olgica Milenkovic, Alon Orlitsky and Shengjun Pan, [*String Reconstruction from Substring Compositions*](https://arxiv.org/pdf/1403.2439v1), arXiv:1403.2439v1 (2014), §6, opening display and R1, p. 7, for the integer-polynomial setting and the possible degree loss. The statement in terms of the first nonzero coefficient, over a semiring or at the zero polynomial, is credited to the pinned declaration.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.reverse_leadingCoeff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Reverse.lean#L258 "Polynomial.reverse_leadingCoeff").
