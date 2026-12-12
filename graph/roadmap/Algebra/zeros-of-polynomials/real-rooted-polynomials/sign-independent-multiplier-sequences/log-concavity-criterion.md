# Positive diagonal multipliers for sign-independent real-rootedness

Let $\gamma=(\gamma_j)$ have strictly positive real entries. It may be a finite list $\gamma_0,\ldots,\gamma_k$ acting on real polynomials of degree at most $k$, or an infinite sequence indexed by $j\ge0$ acting on $\mathbb R[x]$. Its diagonal operator is

$$
T_\gamma\!\left(\sum_j a_jx^j\right)=\sum_j\gamma_j a_jx^j.
$$

In the corresponding polynomial space, let $S$ consist of the polynomials with nonnegative coefficients $a_j$ for which $\sum_j\varepsilon_j a_jx^j$ is real-rooted for every independent choice of signs $\varepsilon_j\in\{-1,1\}$. In particular, the polynomial with the original signs must be real-rooted.

The operator sends every member of $S$ to a real-rooted polynomial if and only if

$$
\gamma_j^2\ge\gamma_{j-1}\gamma_{j+1}
$$

at every interior index: $1\le j<k$ in the finite case and $j\ge1$ in the infinite case. When these inequalities hold, $T_\gamma$ sends $S$ into $S$ itself.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over the real numbers, for the coefficients on which the diagonal operator acts.
- [Real-rooted polynomials](../is-real-rooted.md), for the condition on the complex roots after each choice of coefficient signs.
- [Log-concave sequence](../../../../Combinatorics/symmetric-functions-q-analogues/unimodal-and-log-concave-sequences/is-log-concave.md), applied to the positive multipliers, with the same three-entry inequality at every interior index of an infinite sequence.
- Passare–Rojas–Shapiro, §1, pp. 1–2 of the cited manuscript, for the monomial-diagonal operator, its finite-degree restriction and the sign-independent input class of Definition 1.

## Proof depends on

- Passare–Rojas–Shapiro, §3.1, p. 9: the test inputs $x^m(1+x)^2$ give the necessary inequalities through the discriminant of the remaining quadratic after the monomial is removed.
- Proposition 1 (p. 6), Lemma 4 (pp. 7–8) and §3.1 (p. 9) use the [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md) of each coefficient magnitude and the [Recession cone](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/recession-cone.md) of the relevant component of the complement of the discriminant amoeba to prove sufficiency in finite degree.

## Expansion

State the equivalence for the specified input class and keep the stronger conclusion that the whole class is preserved. In the infinite case each polynomial uses only finitely many multipliers.

## Sources

- Mikael Passare, J. Maurice Rojas and Boris Shapiro, *New multiplier sequences via discriminant amoebae*, *Moscow Mathematical Journal* **11** (2011), no. 3, 547–560. Locators refer to [arXiv:1001.4076v1](https://arxiv.org/abs/1001.4076v1): §1, diagonal operator and finite sequences, p. 1; Definition 1 and Theorem 1, p. 2; §3.1, proof, p. 9.
