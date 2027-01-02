# Exponent intervals forced by maximal coefficient sign variation

Let $f\in\mathbb R[x,y]$ have exactly $t\ge 1$ nonzero monomials. Write

$$
f(x,y)=\sum_{i=1}^{t} b_i x^{\beta_i}y^{\gamma_i},
\qquad \gamma_1\le\gamma_2\le\cdots\le\gamma_t,
$$

where the exponent pairs are distinct nonnegative integer pairs and each $b_i$ is a nonzero real number. For a univariate real polynomial $h$, let $V(h)$ count adjacent changes between positive and negative in its list of coefficients in ascending degree, after the zero coefficients have been removed.

If $V(f(x,x+1))=2t-2$, then for every $i<t$ one has

$$
\beta_t<\beta_i\le\beta_i+\gamma_i<\beta_t+\gamma_t.
$$

Thus each of the other exponent intervals $[\beta_i,\beta_i+\gamma_i]$ lies strictly inside the interval for the last monomial. This is a necessary condition for equality.

## Depends on

- [Sign variations of a polynomial with zero coefficients omitted](../positive-roots-and-sign-variations/coefficient-sign-variation.md), for $V(h)$ after zero coefficients are omitted; reversing the remaining signs preserves the count of changes.
- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md), with two variables over $\mathbb R$, for $f\in\mathbb R[x,y]$ and the substitution $y\mapsto x+1$.
- [Newton support](../../../polynomials/newton-polygon/newton-support.md) gives the distinct exponent pairs indexing the terms of the bivariate polynomial.
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over $\mathbb R$, for the specialization obtained by replacing $y$ with $x+1$.
- [Number of sign changes of a sign pattern](../sign-changes.md), applied to the signs left after zeros have been discarded as in Bihan–El Hilany, §2, p. 2.

## Proof depends on

- [Multiplying by $X + 1$ does not increase the number of sign changes](../sign-variations-x-add-one-mul-le.md) is Lemma 2.1 in the paper; Lemma 2.2 bounds the increase when a polynomial with a prescribed number of terms is added.
- Avendaño's bound, reproduced and proved by Bihan–El Hilany as Proposition 2.4 (p. 3), gives $V(f(x,x+1))\le 2t-2$ by grouping terms with the same exponent of $y$.
- Lemma 2.3 (pp. 2–3) requires strict containment of the added polynomial's exponent interval for equality in Lemma 2.2; the proof of Proposition 2.5 applies this at the successive groups (pp. 3–4).
- [Two new sign changes at one exponent](two-new-sign-changes-at-one-exponent.md)
- [The sign changes of $(X + 1)^n P$ are non-increasing in $n$](../antitone-sign-variations-x-add-one-pow-m.md)

## Expansion

Check the source for the exponent ordering and the equality case. For a direct induction start with $P_t=b_t X^{\beta_t}$ and take $P_i=(X+1)^{\gamma_{i+1}-\gamma_i}P_{i+1}+b_i X^{\beta_i}$ down to $i=1$. Show that a total of $2t-2$ changes requires a gain of two at each addition. Track the least and greatest surviving exponents before each addition, including when consecutive $\gamma_i$ coincide.

## Sources

- F. Bihan and B. El Hilany, [*A sharp bound on the number of real intersection points of a sparse plane curve with a line*](https://doi.org/10.1016/j.jsc.2016.12.003), *Journal of Symbolic Computation* **81** (2017), 88–96. Locators for [arXiv:1506.03309v1](https://arxiv.org/abs/1506.03309v1): definition of $V$ and Lemmas 2.1–2.3, p. 2; Proposition 2.4 (attributed there to M. Avendaño) and Proposition 2.5, p. 3; proof of Proposition 2.5 through p. 4.
- Mathlib, [MvPolynomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Basic.lean#L79 "MvPolynomial") and [Polynomial.signVariations](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/RuleOfSigns.lean#L49 "Polynomial.signVariations"), for the polynomial and sign-count constructions, not the equality-case implication.
