# Bessel operator on a shifted Taylor series

**Lemma (Teschl, §4.2, pp. 122–123, (4.59)–(4.63) and the substitution after (4.66)).** Let $n$ be a positive integer and write $L_n u=z^2u''+zu'+(z^2-n^2)u$. Let $H(z)=\sum_{j\ge0}h_jz^j$ be a convergent Taylor series on a disk about $0$, with $h_j=0$ for $j<0$. For $s=n$ or $s=-n$, on the punctured disk one has

$$z^{-s}L_n(z^sH(z))=\sum_{j\ge0}\bigl(j(j+2s)h_j+h_{j-2}\bigr)z^j.$$

## Proof

Differentiate the series term by term. In the coefficient of $z^{s+j}$, the two derivative terms and the term $-n^2z^sH(z)$ together contribute $\bigl((s+j)(s+j-1)+(s+j)-n^2\bigr)h_j=j(j+2s)h_j$, since $s^2=n^2$. The term $z^2z^sH(z)$ contributes $h_{j-2}$.

## Depends on

- [Bessel’s differential equation](../bessel-differential-equation.md)

## Proof depends on

- [Termwise differentiation of locally normally convergent holomorphic series](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=133), AMS Graduate Studies in Mathematics 140, §4.2, pp. 122–123, (4.59)–(4.63) and the substitution after (4.66).
