# Irreducible factors of $X^n-1$ by degree

Let $q$ be a prime power and $n$ a positive integer. Write $\operatorname{rad}(n)$ for the product of the distinct primes dividing $n$, with $\operatorname{rad}(1)=1$. Assume

$$
\operatorname{rad}(n)\mid(q-1)
\qquad\text{and}\qquad
\bigl(q\not\equiv3\pmod 4\ \text{or}\ 8\nmid n\bigr).
$$

Choose a generator $\theta$ of $\mathbb F_q^\times$, and put $g=\gcd(n,q-1)$, $m=n/g$, and $\ell=(q-1)/g$. The factorization in $\mathbb F_q[X]$ is

$$
X^n-1=\prod_{t\mid m}\ \prod_{\substack{1\le u\le g\\\gcd(u,t)=1}}(X^t-\theta^{u\ell}),
$$

where $t$ ranges over the positive divisors of $m$. The binomials in this product are distinct, monic, and irreducible, and there are no other monic irreducible divisors of $X^n-1$.

For each $t\mid m$ the number of these factors of degree $t$ is $g\varphi(t)/t$. The number of factors in all degrees is

$$
g\prod_{\substack{p\mid m\\p\ \mathrm{prime}}}\left(1+\nu_p(m)\frac{p-1}{p}\right),
$$

where $\varphi$ is Euler's totient and $\nu_p(m)$ is the exponent of $p$ in $m$. The empty product is $1$.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md) supplies the finite field, and [A finite subgroup of the units of an integral domain is cyclic](../../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md) gives the generator used to write the coefficients.
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) supplies the polynomial ring over $\mathbb F_q$; [Monic irreducible polynomials](../../../../../NumberTheory/function-fields/prime-factors-of-given-multiplicity-in-h-free-po/monic-irreducible.md) supplies the class of monic irreducible polynomials over $\mathbb F_q$ whose members dividing $X^n-1$ the statement lists and counts.
- [Euler's totient function](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md) counts the residue classes coprime to $t$ in the degree formula.

## Proof depends on

- Lemma 2.1 (v2, p. 2), the Lidl–Niederreiter criterion recalled by the authors, says that for $t\ge2$ and $a\in\mathbb F_q^\times$ whose multiplicative order is $r$ (as in [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)), the binomial $X^t-a$ is irreducible exactly when $\operatorname{rad}(t)\mid r$, $\gcd(t,(q-1)/r)=1$, and $4\mid t$ implies $q\equiv1\pmod 4$.
- Lemma 2.3 (v2, p. 2) gives the divisibility test for $t\ge1$ and $a\in\mathbb F_q^\times$: $X^t-a$ divides $X^n-1$ exactly when $t\mid n$ and the order of $a$ divides $\gcd(q-1,n/t)$.

## Expansion

Formalize the indexed factorization, its irreducibility and distinctness assertions, and the two counts with the same positive-divisor indexing.

## Sources

- F. E. Brochero Martínez, C. R. Giraldo Vergara and L. Batista de Oliveira, *Explicit factorization of $x^n-1\in\mathbb F_q[x]$*, [journal article](https://doi.org/10.1007/s10623-014-0005-y), *Designs, Codes and Cryptography* **77** (2015), no. 1, 277–286. Locators for [arXiv:1404.6281v2](https://arxiv.org/pdf/1404.6281v2): §2 conventions and Lemmas 2.1 and 2.3 on p. 2; Theorem 3.2 on pp. 3–5; Corollary 3.3(a)–(b) and its proof on pp. 5–6.
