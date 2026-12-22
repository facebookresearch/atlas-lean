# Frobenius-compatible operations on a set of roots

Fix a prime power $q$ and write $\sigma(t)=t^q$ on an algebraic closure of $\mathbb F_q$. Let $G$ be a nonempty subset of this closure that is stable under $\sigma$. A **diamond product** is a binary operation $\diamond:G\times G\to G$ for which

$$\sigma(a\diamond b)=\sigma(a)\diamond\sigma(b)\qquad(a,b\in G).$$

This condition concerns the simultaneous action on the two inputs. It does not require that the operation be associative or that $G$ be a group.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-fields/finite-field-existence.md)
- [Every field has an algebraic closure](../../algebraic-closures/algebraic-closure-existence.md)

## Proof depends on

None; this is a definition.

## Expansion

Define the operation on the stable subset and express its compatibility with the $q$-power map as in Munemasa–Nakamura, §1, equation (1), p. 1.

## Related results

- [The $q$-th power map is an automorphism fixing exactly $\mathbb{F}_q$](../../../finite-fields/structure-of-finite-fields/frobenius-is-an-automorphism.md)

## Sources

- A. Munemasa and H. Nakamura, *A Note on the Brawley–Carlitz Theorem on Irreducibility of Composed Products of Polynomials over Finite Fields*, in *Arithmetic of Finite Fields* (WAIFI 2016), Lecture Notes in Computer Science 10064, Springer, pp. 84–92, §1, equation (1) (not read; unverified).
- A. Munemasa and H. Nakamura, [*A Note on the Brawley–Carlitz Theorem on Irreducibility of Composed Products of Polynomials over Finite Fields*](https://arxiv.org/pdf/1602.02361v1), arXiv:1602.02361v1 (7 February 2016), §1, p. 1, equation (1), for the operation used in the Brawley–Carlitz construction.
