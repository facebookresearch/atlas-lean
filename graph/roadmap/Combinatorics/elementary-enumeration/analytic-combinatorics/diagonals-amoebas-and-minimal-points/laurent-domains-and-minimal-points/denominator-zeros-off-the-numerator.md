# Denominator zeros where the numerator does not vanish

Let $A,H\in\mathbb C[z_1,\ldots,z_n]$ be relatively prime, with $n\ge 1$ and $H\ne 0$, and let $w\in\mathbb C^n$ satisfy $H(w)=0$. Then every neighbourhood of $w$ in $\mathbb C^n$ contains a point $p$ with $H(p)=0$ and $A(p)\ne 0$.

The proof follows Melczer's route through the [elimination identity](elimination-identity-for-coprime-polynomials.md), with $w$ moved to the origin. It needs two steps that neither book proves. First, a linear change of variables after which $H(0,\ldots,0,z_n)$ is not identically zero; this is Melczer's Problem 3.2, an exercise. Second, a root of $H(\hat z,\cdot)$ close to $0$ for every $\hat z$ close to the origin: Melczer takes "any root", but the argument needs one near $0$. That root comes from the continuity of the roots of a polynomial in its coefficients, a step derived here; the linked statement of continuity applies to perturbations of the same degree, which a change of variables making the coefficient of the highest power of $z_n$ in $H$ a nonzero constant provides. The proof in Pemantle, Wilson and Melczer argues instead through the irreducible factors of $H$.

## Depends on

None.

## Proof depends on

- [Eliminating the last variable from two coprime polynomials](elimination-identity-for-coprime-polynomials.md)
- [Roots of a polynomial depend continuously on its coefficients](../../../../../Analysis/complex-analysis/zeros-of-polynomials/roots-of-a-polynomial-depend-continuously-on-its-coefficients.md)

## Expansion

A complete expansion adds a page for the linear change of variables: for a nonzero $H\in\mathbb C[z_1,\ldots,z_n]$ there is an invertible linear change of variables after which the coefficient of the highest power of $z_n$ in $H$ is a nonzero constant, so that $H(\hat z,\cdot)$ has the same degree for every $\hat z\in\mathbb C^{n-1}$. Melczer's Problem 3.2 asks for the weaker property that $H(0,\ldots,0,z_n)$ is not identically zero. The step follows from the fact that a nonzero homogeneous polynomial over $\mathbb C$ is nonzero at some point.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024; read in the authors' PDF, whose page numbers are those of the printed book: §6.4, the proof of Lemma 6.31, printed p. 169. <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
- Stephen Melczer, *An Invitation to Analytic Combinatorics: From One to Several Variables*, Texts & Monographs in Symbolic Computation, Springer, 2021; read in the author's submitted manuscript (2020), with that manuscript's numbering and page numbers: §3.1, the proof of Proposition 3.2, pp. 98–99, and Problem 3.2. <https://melczer.ca/files/Melczer-SubmittedManuscript.pdf>
