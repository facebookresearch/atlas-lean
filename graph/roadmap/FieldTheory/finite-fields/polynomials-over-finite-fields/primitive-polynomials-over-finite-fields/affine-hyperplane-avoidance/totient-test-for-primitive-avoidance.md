# A totient test for a positive primitive-element count

Let $q$ be a prime power, let $n\ge 2$ be an integer, and let $A_1,\ldots,A_n$ be distinct $\mathbb F_q$-affine hyperplanes in $E=\mathbb F_{q^n}$. Suppose that the intersection of each nonempty subfamily indexed by $J\subseteq\{1,\ldots,n\}$ is a translate of an $\mathbb F_q$-linear subspace of dimension $n-|J|$. Set $S=\bigcap_{i=1}^n(E\setminus A_i)$ and write $\varphi$ for Euler's totient function. If

$$
(q-1)^n+\varphi(q^n-1)>q^n,
$$

then the number of elements of $S\cap E^\times$ of multiplicative order $q^n-1$ is positive.

## Depends on

- [The avoidance set of affine hyperplanes](hyperplane-avoidance-set.md)
- [The Galois field with pⁿ elements](../../../finite-field-existence.md)
- [Submodule](../../../../../Algebra/modules/submodule.md)
- [Hyperplane arrangement](../../../../../Combinatorics/partially-ordered-sets/m-bius-algebras-and-flag-vectors/is-hyperplane-arrangement.md)
- [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Euler's totient function](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)

## Proof depends on

- [Cardinality of the avoidance set in general position](avoidance-set-cardinality.md)

## Sources

- Arthur Fernandes and Lucas Reis, "On primitive elements of finite fields avoiding affine hyperplanes", Finite Fields and Their Applications 76 (2021), article 101911, doi:10.1016/j.ffa.2021.101911; arXiv:2104.10251v1, §3.1(b), p. 7.
