# Subfield-valued powers have no nonzero linear translator

Fix a prime $p$ and positive integers $k,r$ with $r>1$. Put $n=rk$, take $E=\mathbb F_{p^n}$, and let $K=\mathbb F_{p^k}$ be its subfield of size $p^k$. For $1\le d\le p^n-1$, consider $f:E\to E$, $f(x)=x^d$.

**(i)** The inclusion $f(E)\subseteq K$ holds exactly for the exponents

$$
d=j\frac{p^n-1}{p^k-1},\qquad 1\le j\le p^k-1,\quad j\in\mathbb Z.
$$

**(ii)** For every exponent in this list, the resulting function $f:E\to K$ has no linear translator. More explicitly, there is no pair $(\gamma,b)\in E^\times\times K$ for which

$$
f(x+u\gamma)-f(x)=ub\qquad\text{for every }x\in E\text{ and every }u\in K.
$$

The direction $\gamma$ must be nonzero; the parameter $b$ is allowed to be zero. The first part asks for containment of the image, not surjectivity onto $K$.

## Depends on

- Use [The Galois field with pⁿ elements](../../../../finite-field-existence.md) for the ambient field and [Subfield](../../../../../../Algebra/rings-and-fields/subfield.md) for the copy of $K$ inside it.
- [The subfields of $\mathbb{F}_{p^n}$ correspond to the divisors of $n$](../../../../structure-of-finite-fields/subfields-correspond-to-divisors.md): since $k$ divides $n$, $E$ has exactly one subfield with $p^k$ elements, which is $K$.
- In [Polynomials in one variable over a semiring](../../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), evaluate $X^d$ in $E$, with the stated positive exponent range so that the value at zero is fixed as well.

## Proof depends on

- The elements of $K$ are exactly the roots in $E$ of $X^{p^k}-X$: each element of $K$ is a root by [Every element of a field with $q$ elements satisfies $a^q = a$](../../../../structure-of-finite-fields/every-element-is-a-root-of-x-pow-q-sub-x.md) applied to $K$, and there are no other roots by the root bound linked below.
- By [A finite subgroup of the units of an integral domain is cyclic](../../../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md), a generator of $E^\times$ tests whether every nonzero $d$-th power satisfies $z^{p^k-1}=1$, giving the divisibility $p^n-1\mid d(p^k-1)$ in part (i).
- At $u=1$, formula (3) gives the coefficient $\binom{d}{t}\gamma^{d-t}$ of $X^t$ in $(X+\gamma)^d-X^d$ for $0<t<d$; any nonzero such coefficient rules out a constant function on $E$ by [A polynomial over an integral domain has at most as many roots as its degree](../../../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md), since the difference has degree less than $p^n$.
- The base-$p$ digits of $d=j(1+p^k+\cdots+p^{(r-1)k})$ consist of $r$ copies of the $k$-digit block for $j$ (padded with zeros), so choosing a nonzero digit in position $s$ of the lowest block gives $0<t=p^s<d$ and Lucas' theorem (Theorem 3) makes $\binom{d}{t}$ nonzero modulo $p$.

## Expansion

Formalize Proposition 1(i)–(ii) of Cepak, Charpin and Pasalic (arXiv v2, pp. 4–5). A good expansion links a page for Lucas' theorem on binomial coefficients modulo a prime (Theorem 3 of the source, p. 4), which has no page in the graph; pinned Mathlib proves it in `Mathlib/Data/Nat/Choose/Lucas.lean`. It also links pages for the coefficient formula (3) for $(X+\gamma)^d-X^d$ and for the base-$p$ digits of $d$.

## Related results

Kyureghyan's results start with a function that *has* a translator: [When a linear translator gives a permutation](../permutation-or-equal-fibers.md), [Inverse of a permutation defined by a linear translator](../inverse-map.md), and [Fixed points and cycle lengths of a translator permutation](../lengths-of-the-cycles.md). Here it is the translator hypothesis itself that fails.

## Sources

- Nastja Cepak, Pascale Charpin and Enes Pasalic, [*Permutations via linear translators*](https://doi.org/10.1016/j.ffa.2016.11.009), *Finite Fields and Their Applications* **45** (2017), 19–42; Zbl 1376.12003. Locators for [arXiv:1609.09291v2](https://arxiv.org/abs/1609.09291v2): Definition 1 on p. 3; Theorem 3, coefficient formula (3), exponent formula (4) and Proposition 1 on p. 4; the proof of part (ii) continues on p. 5.
