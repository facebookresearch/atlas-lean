# Associated Legendre functions on the interval

For integers $0\le m\le n$ and $-1<x<1$, use the convention

$$
P_n^m(x)=\frac{(-1)^m}{2^n n!}(1-x^2)^{m/2}\frac{d^{\,n+m}}{dx^{\,n+m}}(x^2-1)^n.
$$

Here $P_n=\frac{1}{2^n n!}\frac{d^{\,n}}{dx^{\,n}}(x^2-1)^n$ is the ordinary Legendre polynomial. Also, $P_n^m(x)=(-1)^m(1-x^2)^{m/2}P_n^{(m)}(x)$, where the superscript in parentheses denotes differentiation.

## Remarks

The source's claims beyond the statement above. The functions $P_n^m$ satisfy the associated Legendre equation $((1-x^2)u')'+\bigl(n(n+1)-\tfrac{m^2}{1-x^2}\bigr)u=0$ and index the spherical harmonics (Ivrii, 2021, (8.1.12)–(8.1.13), p. 271). They are the eigenfunctions, with eigenvalues $n(n+1)$ for $n=m,m+1,\ldots$, of the finite-energy singular Sturm–Liouville problem of order $m$ on $(-1,1)$; for $m=0$ see [Legendre polynomial eigenmodes](legendre-polynomial-eigenmodes.md) (Hunter and Nachtergaele, 2001, Example 10.32, p. 272).

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=29), World Scientific, §10.5, Example 10.32, p. 272, the two formulas for the Legendre functions and the convention for order zero.
- Victor Ivrii, [*Partial Differential Equations*, §8.1.1, (8.1.11) and (8.1.13), p. 271](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=281), Toronto PDF build of 28 January 2026, read 16 December 2026 (preface dated 7 June 2021). These formulas specify the unshifted ordinary polynomial and the sign and normalization of its associated functions.
