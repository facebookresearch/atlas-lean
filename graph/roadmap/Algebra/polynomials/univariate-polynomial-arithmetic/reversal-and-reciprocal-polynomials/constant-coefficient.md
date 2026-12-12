# The constant coefficient after reversal

For a polynomial $f$ over a unital semiring $R$, let $\operatorname{rev}(f)$ denote the reversal through its own degree. Then

$$[X^0]\operatorname{rev}(f)=\operatorname{lc}(f),$$

where $\operatorname{lc}(f)$ is its leading coefficient, taken to be $0$ for the zero polynomial. The identity does not assume that $f$ is monic.

## Sources

- Jayadev Acharya, Hirakendu Das, Olgica Milenkovic, Alon Orlitsky and Shengjun Pan, [*String Reconstruction from Substring Compositions*](https://arxiv.org/pdf/1403.2439v1), arXiv:1403.2439v1 (2014), proof of Lemma 12, p. 11, for the constant coefficient of the reciprocal in the discussion of complex roots.
- Zhengjun Cao and Hanyue Cao, [*Note on fast division algorithm for polynomials using Newton iteration*](https://arxiv.org/pdf/1112.4014v1), arXiv:1112.4014v1 (2011), §2, p. 2, after equation (1), for the monic divisor whose reversal has constant coefficient one. The semiring identity is not restricted to monic polynomials.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.coeff_zero_reverse](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Reverse.lean#L223 "Polynomial.coeff_zero_reverse").
