# Eliminating the last variable from two coprime polynomials

Let $d\ge 1$ and let $G,H\in\mathbb C[z_1,\ldots,z_d]$ be relatively prime, that is, without a common factor of positive degree. Then there are polynomials $b,c\in\mathbb C[z_1,\ldots,z_d]$ and a nonzero polynomial $a\in\mathbb C[z_1,\ldots,z_{d-1}]$ in the first $d-1$ variables, a nonzero constant when $d=1$, with

$$a(z_1,\ldots,z_{d-1})=b(z)\,G(z)+c(z)\,H(z).$$

## Depends on

None.

## Proof depends on

- [Gauss's lemma for divisibility by a primitive polynomial](../../../../../RingTheory/factorization-domains/gauss-lemma-for-divisibility-by-a-primitive-polynomial.md)
- [Bézout’s identity for a greatest common divisor](../../../../../RingTheory/factorization-domains/euclidean-domains/bezout.md)

## Proof outline

Following the source: $G$ and $H$ stay coprime as elements of $K[z_d]$, with $K=\mathbb C(z_1,\ldots,z_{d-1})$, by Gauss's lemma over the ring $\mathbb C[z_1,\ldots,z_{d-1}]$. Bézout's identity in $K[z_d]$ then writes $1$ as a combination of $G$ and $H$ with coefficients in $K[z_d]$, and clearing the denominators of these coefficients gives $a$, $b$ and $c$.

## Sources

- Stephen Melczer, *An Invitation to Analytic Combinatorics: From One to Several Variables*, Texts & Monographs in Symbolic Computation, Springer, 2021; read in the author's submitted manuscript (2020), with that manuscript's numbering and page numbers: §3.1, the proof of Proposition 3.2, Eq. (3.1), p. 98. <https://melczer.ca/files/Melczer-SubmittedManuscript.pdf>
