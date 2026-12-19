# Galois groups of the negative-parameter Laguerre family

Let $n\ge 1$ and $23\le r\le60$ be integers. With the sign convention of Jindal–Laishram–Sarma, write the monic integer polynomial as

$$ P_{n,r}(x)=n!L_n^{(-1-n-r)}(x)=\sum_{j=0}^n\frac{n!}{j!}\binom{n-j+r}{n-j}x^j. $$

Let $G_{n,r}$ be the Galois group of the splitting field of $P_{n,r}$ over $\mathbb Q$, acting on its $n$ roots. Define the following set of ordered pairs, with the degree $n$ first:

$$
\begin{aligned}
E=\{&(4,24), (5,28), (24,25), (25,24), (28,23), (28,29),\\
    &(32,33), (33,36), (36,37), (40,41), (44,45), (48,49),\\
    &(48,51), (49,48), (49,50), (52,53), (56,57)\}.
\end{aligned}
$$

In this permutation action, $G_{n,r}=A_n$ for $(n,r)\in E$ and $G_{n,r}=S_n$ for $(n,r)\notin E$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Every polynomial over a field has a splitting field](../../../../FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md)
- [The Galois group acts faithfully on the roots](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/faithful-permutation-of-roots.md)
- [Symmetric group: the group of permutations of a set](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [Alternating group on a finite set](../../../../GroupTheory/permutation-groups/symmetric-groups/alternating-group.md)

## Proof depends on

- [Irreducibility of the negative-parameter Laguerre family over the rationals](irreducibility-over-the-rationals.md), used at the start of §5.
- [Separability of irreducibles in characteristic zero](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/irreducibles-in-characteristic-zero.md), for the distinct roots in characteristic zero.
- [Sign of a permutation of a finite set](../../../../GroupTheory/permutation-groups/symmetric-groups/sign-of-a-permutation/sign-of-a-permutation.md), for the distinction between even and odd permutations.
- The authors use the Newton-index and discriminant criteria recalled in Lemmas 2.3–2.4 (v1, p. 4), Schur’s discriminant formula as recalled on p. 2, and the finite group computations and remaining cases in §5.

## Expansion

Use §5 of arXiv v1 for the finite cases and the alternating-group containment and discriminant tests outside them.

## Sources

- Ankita Jindal, Shanta Laishram and Ritumoni Sarma, [*Irreducibility and Galois groups of generalized Laguerre polynomials $L_n^{(-1-n-r)}(x)$*](https://doi.org/10.1016/j.jnt.2017.08.003), *Journal of Number Theory* **183** (2018), 388–406. Locators in the authors’ [arXiv:1901.01071v1](https://arxiv.org/pdf/1901.01071v1): normalizations and Galois group notation on pp. 1–2; Theorem 1.1(ii) on p. 2, proof in §5.
