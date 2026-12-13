# Denominator zeros where the numerator does not vanish

Let $A,H\in\mathbb C[z_1,\ldots,z_n]$ be relatively prime, with $n\ge 1$ and $H\ne 0$, and let $w\in\mathbb C^n$ satisfy $H(w)=0$. Then every neighbourhood of $w$ in $\mathbb C^n$ contains a point $p$ with $H(p)=0$ and $A(p)\ne 0$.

## Depends on

None.

## Proof depends on

- [Eliminating the last variable from two coprime polynomials](elimination-identity-for-coprime-polynomials.md)
- [Roots of a polynomial depend continuously on its coefficients](../../../../../Analysis/complex-analysis/zeros-of-polynomials/roots-of-a-polynomial-depend-continuously-on-its-coefficients.md)
- [The complement of the zero set is dense](../../../../../Analysis/complex-analysis/several-complex-variables/zero-sets-of-holomorphic-functions/subset-closure-set-of-ne-zero.md)

## Expansion

The proof follows Melczer's route. Move $w$ to the origin. Make an invertible linear change of variables after which the coefficient of the highest power of $z_n$ in $H$ is a nonzero constant, so that $H(\hat z,\cdot)$, with $\hat z=(z_1,\ldots,z_{n-1})$, has the same degree for every $\hat z$ and the continuity of roots applies; $A$ and $H$ stay relatively prime, since the change is a ring automorphism. Take the [elimination identity](elimination-identity-for-coprime-polynomials.md) $a(\hat z)=b(z)A(z)+c(z)H(z)$ with $a\ne 0$, and choose $\hat z$ near $0$ with $a(\hat z)\ne 0$. Take a root $t$ of $H(\hat z,\cdot)$ near $0$. Then $a(\hat z)=b(\hat z,t)\,A(\hat z,t)$, so $A(\hat z,t)\ne 0$ at the point $(\hat z,t)$ near the origin.

A complete expansion adds a page for the linear change of variables: for a nonzero $H\in\mathbb C[z_1,\ldots,z_n]$ there is an invertible linear change of variables after which the coefficient of the highest power of $z_n$ in $H$ is a nonzero constant. Melczer's Problem 3.2 asks for the weaker property that $H(0,\ldots,0,z_n)$ is not identically zero.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024; read in the authors' PDF, whose page numbers are those of the printed book: §6.4, the proof of Lemma 6.31, printed p. 169. <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
- Stephen Melczer, *An Invitation to Analytic Combinatorics: From One to Several Variables*, Texts & Monographs in Symbolic Computation, Springer, 2021; read in the author's submitted manuscript (2020), with that manuscript's numbering and page numbers: §3.1, the proof of Proposition 3.2, pp. 98–99, and Problem 3.2. <https://melczer.ca/files/Melczer-SubmittedManuscript.pdf>
