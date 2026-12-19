# Inverse of a permutation defined by a linear translator

Let $K=\mathbb F_q\subseteq E=\mathbb F_{q^n}$, where $q$ is a prime power and $n\ge1$. Suppose $f:E\to K$, $\gamma\in E\setminus\{0\}$ and $b\in K$ satisfy $f(x+u\gamma)-f(x)=ub$ for every $x\in E$ and every $u\in K$. If $b\ne-1$, the inverse of $T(x)=x+\gamma f(x)$ is the following map on $E$:

$$T^{-1}(y)=y-\frac{\gamma}{1+b}\,f(y).$$

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md)
- [Subfield](../../../../../Algebra/rings-and-fields/subfield.md)
- [A function on a nonempty set has a left inverse if and only if it is injective](../../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/one-sided-inverses.md)

## Proof depends on

- [When a linear translator gives a permutation](permutation-or-equal-fibers.md), for bijectivity in the case $1+b\ne0$.
- [Closed form of a first-order affine recurrence](../../../../../Algebra/algebraic-identities/first-order-affine-recurrences/eq-pow-mul-add-geom-sum.md), for the geometric sum in the iterate formula.
- [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md), for the order of $1+b$ when $b\ne0$.

Kyureghyan’s Lemma 4 gives the coefficient of $\gamma f(x)$ in the displacement after repeated applications of $T$; Theorem 4 uses the preceding iterate of the identity return to obtain the inverse.

## Expansion

Formalize the inverse from the iterate formula in Kyureghyan, §2, Lemma 4 and Theorem 4 (pp. 6–7).

## Related results

- [Permutation polynomial over a finite field](../is-permutation-polynomial.md)

## Sources

- Gohar M. Kyureghyan, [*Constructing permutations of finite fields via linear translators*](https://arxiv.org/pdf/0903.0743v2), arXiv:0903.0743v2 (8 May 2009), §2, equation (2) (pp. 2–3), Lemma 4 (p. 6) and Theorem 4 (p. 7). Published in *Journal of Combinatorial Theory, Series A* 118 (2011), 1052–1061.
