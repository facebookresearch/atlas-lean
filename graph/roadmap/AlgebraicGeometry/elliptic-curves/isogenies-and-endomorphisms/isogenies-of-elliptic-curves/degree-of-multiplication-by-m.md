# Multiplication by m has degree m squared

For a nonzero integer $m$, multiplication by $m$ on an elliptic curve is a nonzero isogeny of degree $m^2$, in every characteristic.

Let $E$ be an elliptic curve over a field $k$ and $m$ a nonzero integer. Then the [isogeny](isogeny-of-elliptic-curves.md) $[m]\colon E\to E$, $P\mapsto mP$, is nonzero and

$$
\deg[m]=m^2 .
$$

For $m=0$ the map $[0]$ is the zero isogeny, of degree $0=0^2$. When $[m]$ is separable is the subject of [Multiplication by m is separable exactly when the characteristic does not divide m](separability-of-multiplication-by-m.md).

## Depends on

- [Isogeny of elliptic curves](isogeny-of-elliptic-curves.md)

## Proof depends on

- [`x`-coordinate of `n • (x, y)`](../function-field-pullbacks-on-a-weierstrass-curve/zsmul-some-eq-some-div.md), for the $x$-coordinate $\Phi_n(x)/\Psi\mathrm{Sq}_n(x)$ of $nP$ when $\psi_n(P)\ne0$, on a general Weierstrass model, in every characteristic
- [`ψₙ` squared on the curve, over a field](../../../not-yet-classified/eval-eval-sq.md), for $\psi_n^2=\Psi\mathrm{Sq}_n(x)$ on the curve
- [The polynomial Φₙ of a Weierstrass curve has degree n²](degree-of-phi-n.md)
- [The polynomial ΨSqₙ of a Weierstrass curve has degree at most n² − 1](degree-bound-of-psi-sq-n.md)
- [`Φₙ` and `ΨSqₙ` are coprime](../../../not-yet-classified/is-coprime-sq.md), over an algebraic closure of $k$, for $n\gt 0$
- [The coordinates of the negative point](../../weierstrass-equations-and-coordinates/negation-of-an-affine-weierstrass-point/the-coordinates-of-the-negative-point.md), for the $x$-coordinate of $-P$
- [The degree of an isogeny is the degree of its x-coordinate map](degree-from-the-x-coordinate.md)

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Spring 2021, [Lecture 5: Isogeny kernels and division polynomials](https://math.mit.edu/classes/18.783/2021/LectureNotes5.pdf), Theorem 5.25 and the first part of its proof, through Theorem 5.21, Lemma 5.22, Corollary 5.23 and Lemma 5.24, for curves $y^2=x^3+Ax+B$; footnotes 1 and 5 for general Weierstrass models.
- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 9, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf) (numbering of the extended version), Lemma 9.6.11 and Corollary 9.6.28.
- Denis X. Charles, Eyal Z. Goren, Kristin E. Lauter, "Cryptographic Hash Functions from Expander Graphs", *Journal of Cryptology* 22 (2009) 93–113, [doi:10.1007/s00145-007-9002-x](https://doi.org/10.1007/s00145-007-9002-x), Section 2.2 (not read; unverified).
