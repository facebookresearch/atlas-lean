# The powerful basis isomorphism for a cyclotomic plaintext ring

Let $m_1,\ldots,m_t$ be pairwise coprime positive integers, $t\ge 1$,
and put $m=\prod_{i=1}^t m_i$. Take a prime $p$ not dividing $m$ and an
integer $a\ge 1$. Write $A=\mathbb Z/p^a\mathbb Z$ and $\Phi_n$ for the
$n$th cyclotomic polynomial, with coefficients reduced in $A$.

The substitution $X_i\mapsto X^{m/m_i}$ for $1\le i\le t$ induces a ring
isomorphism

$$
\operatorname{PowToPoly}:
A[X_1,\ldots,X_t]/(\Phi_{m_1}(X_1),\ldots,\Phi_{m_t}(X_t))
\longrightarrow A[X]/(\Phi_m(X)).
$$

## Depends on

- [Plaintext Ring](../../../privacy-preserving-machine-learning/encrypted-inference/plaintext-ring.md)

## Proof depends on

None.

## Sources

- Shai Halevi and Victor Shoup, "Bootstrapping for HElib", *Journal of Cryptology* 34, article 7 (2021), [authors' version of 18 October 2020](https://shoup.net/papers/boot.pdf), §4.1, p. 9, powerful basis and the map $\operatorname{PowToPoly}$.
