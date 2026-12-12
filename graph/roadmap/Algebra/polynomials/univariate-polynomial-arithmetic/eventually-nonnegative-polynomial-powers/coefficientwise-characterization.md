# Characterization of eventual coefficientwise nonnegativity

A real polynomial $f$ is *eventually nonnegative* if there is an integer $M$ such that every coefficient of $f^m$ is nonnegative for every integer $m\ge M$ with $m\ge 0$.

For a real polynomial $g$, the two conditions in the characterization are as follows:

- **Strong positivity:** $g$ is nonzero and $|g(z)|<g(|z|)$ whenever $z\in\mathbb C\setminus[0,\infty)$.
- **Positive covering:** write $d=\deg g$. The constant and leading coefficients of $g$ are positive. For each of the two polynomials $h(z)=g(z)$ and $h(z)=z^d g(1/z)$, put $S_+(h)=\{j:[z^j]h>0\}$ and $S_-(h)=\{j:[z^j]h<0\}$, where $[z^j]h$ denotes the coefficient of $z^j$. Every index in $S_-(h)$ must be a sum of $d$ indices from $S_+(h)$, with repetition allowed.

For nonconstant $f\in\mathbb R[z]$, Michelen and Sahasrabudhe prove that $f$ is eventually nonnegative if and only if there are nonnegative integers $k,\ell$ and a real polynomial $g$ satisfying both conditions above such that

$$
f(z)=z^k g(z^\ell).
$$

## Depends on

- [Polynomials in one variable over a semiring](../polynomial-ring.md), here with real coefficients, for coefficientwise signs, powers and substitution.
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md), for the strict comparison between the complex value of $g$ and its value on the nonnegative real axis.
- [Sumset of a finite set of natural numbers](../../../../Combinatorics/additive-combinatorics/sidon-sets-difference-sets/sidon-sets/sumset.md) illustrates the two-summand operation; Definition 2 (p. 3) uses its $d$-fold version on the indices with positive coefficients, first for $g$ and then for its reversal.
- Polynomial reversal reads the coefficients in descending instead of ascending degree, as in the second test of Definition 2.

## Proof depends on

- Lemma 17 (pp. 13–14) extracts the monomial factor and the common spacing of the exponents for the necessity direction, using an odd power for the strict modulus comparison and coefficient products for the covering test.
- For sufficiency, Lemma 10 (p. 7) controls the low-degree coefficients after normalization; the proof on p. 14 uses it for the polynomial and its reversal to treat both ends of the coefficient list.
- Lemma 11 (p. 7), credited there to De Angelis, gives positivity in the interior range from strong positivity and positive endpoint coefficients.

## Expansion

Formalize the equivalence in Theorem 3 with its two-sided covering test and the stated monomial factor and exponent substitution.

## Sources

- M. Michelen and J. Sahasrabudhe, [*A characterization of polynomials whose high powers have non-negative coefficients*](https://doi.org/10.19086/da.18560), *Discrete Analysis* (2020), paper 20, 16 pp. Locators for [arXiv:1910.06890v3](https://arxiv.org/abs/1910.06890v3): strong positivity (1) and eventual nonnegativity, p. 2; Definition 2 and Theorem 3, p. 3; Lemmas 10–11, p. 7; Lemma 17 and the proof of Theorem 3, pp. 13–14.
- Mathlib, [Polynomial.reverse](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Reverse.lean#L216 "Polynomial.reverse") and [Polynomial.coeff_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Coeff.lean#L99 "Polynomial.coeff_mul"), for reversal and coefficient multiplication, not the classification.
