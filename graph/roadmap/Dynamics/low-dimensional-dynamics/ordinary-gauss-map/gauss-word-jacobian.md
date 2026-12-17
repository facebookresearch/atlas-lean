# The absolute Jacobian of a Gauss inverse word

Let $m$ be Lebesgue length on $I=[0,1]$. For a word $w=(k_1,\ldots,k_n)$ of positive integers with $n\ge1$, let $b_w$ be its extended inverse Gauss branch and $C_w$ its irrational cylinder. Let $(q',q)$ be the bottom row of its digit-ordered convergent matrix. Set $L_w=m(C_w)=m(b_w(I))$; the equality holds because the omitted points are rational and have length zero. For every $y\in I$,

$$
\frac{L_w}{2}\le |b_w'(y)|=\frac{1}{(q+q'y)^2}\le 2L_w.
$$

At $y=0$ and $y=1$, the derivative is that of the fractional-linear formula extended to a neighborhood of the endpoint.

## Depends on

- [The inverse Gauss branch for a digit word](gauss-word-inverse.md)
- [Convergent matrix](../../../NumberTheory/continued-fractions-expansions/part-01/gauss-kuzmin-masses-of-continued-fraction-string/convergent-matrix.md)

## Proof depends on

None.

## Sources

- Yves Benoist and Frédéric Paulin, Systèmes dynamiques élémentaires, École normale supérieure course notes (2000–2003 courses), proof of Lemma 6.8, p. 51, https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf (PDF SHA-256 prefix edd667791e6dd12d).
