# Natural density of polynomials admitting an Eisenstein shift

Fix an integer $n\ge 3$. Identify $(a_0,\ldots,a_n)\in\mathbb Z^{n+1}$ with $f(X)=\sum_{j=0}^n a_jX^j$. Let $S_n$ consist of the vectors with $a_n\ne0$ for which there are an integer $i$ and a prime $p$ satisfying the following condition. Writing $f(X+i)=\sum_{j=0}^n b_jX^j$, one has

$$
p\nmid b_n,\qquad p\mid b_j\quad(0\le j<n),\qquad p^2\nmid b_0.
$$

Thus the translated polynomial is Eisenstein at $p$. The natural density of $S_n$ exists and is given by

$$
\lim_{B\to\infty}\frac{\#\bigl(S_n\cap[-B,B)^{n+1}\bigr)}{(2B)^{n+1}}
=1-\prod_{p\ {\rm prime}}\left(1-\frac{(p-1)^2}{p^{n+1}}\right).
$$

Here $B$ ranges over positive integers. The denominator counts the full coefficient box; the numerator counts polynomials of degree exactly $n$, without fixing the leading coefficient.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) gives the coefficient coordinates, here over $\mathbb Z$; [The polynomial shift is the Taylor shift](../../../../Analysis/special-functions/bernoulli-polylog-clausen/inverting-shift-and-difference-operators/chapter5-polynomial-shift-eq-taylor.md) identifies the substitution in the Eisenstein test.
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md), for the coefficient divisibility conditions and the primes indexing the product.
- Micheli–Schnyder, Definitions 1–4 (pp. 2–3 of the cited manuscript), specify the Eisenstein coefficients, the integer shifts, and the density taken in half-open boxes of the full lattice.

## Proof depends on

- In [The ring of p-adic integers](../../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md), the admissible shifts for one prime form one residue class modulo $p$ whenever there is a shift; Lemmas 6–7 compute the measure of the shifted locus as $(p-1)^2/p^{n+1}$.
- Lemma 8 is the Poonen–Stoll local-to-global principle used by Micheli–Schnyder: the product of the complementary local measures gives the density of satisfying none of the local conditions once their large-prime tail has upper density tending to zero.
- The discriminant is unchanged by translation and is nonzero and divisible by $p^{n-1}$ for a polynomial admitting a $p$-Eisenstein shift; the proof of Theorem 9 uses this to bound the primes appearing in a coefficient box.
- Counting reductions of the form $c(X-j)^n$ over the field with $p$ elements, together with the [Prime number theorem](../../../../NumberTheory/distribution-of-primes/prime-number-theorem/prime-number-theorem/prime-number-theorem.md), yields the required tail estimate for $n\ge3$ (pp. 5–6).

## Expansion

Formalize the density in Theorem 9, using the shift convention of Definition 4 and the coefficient boxes of Definition 2.

## Sources

- G. Micheli and R. Schnyder, [*The density of shifted and affine Eisenstein polynomials*](https://doi.org/10.1090/proc/13097), *Proceedings of the American Mathematical Society* **144** (2016), no. 11, 4651–4661. Locators for [arXiv:1507.02753v1](https://arxiv.org/abs/1507.02753v1): Definitions 1–4, pp. 2–3; Lemmas 6–8, pp. 3–4; Theorem 9, equation (2), p. 4, and its proof through p. 6.
- Mathlib, [Polynomial.IsEisensteinAt](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Eisenstein/Basic.lean#L56 "Polynomial.IsEisensteinAt"), for the Eisenstein predicate applied to $(p)$ in $\mathbb Z$, not the density formula.
