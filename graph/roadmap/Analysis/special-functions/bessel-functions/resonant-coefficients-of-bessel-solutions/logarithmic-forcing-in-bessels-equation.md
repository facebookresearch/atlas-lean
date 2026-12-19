# Logarithmic forcing in Bessel’s equation

**Lemma (Teschl, §4.2, p. 116, (4.23); p. 121, (4.51); pp. 122–123, (4.59)–(4.60) and (4.67)–(4.68)).** Let $n$ be a positive integer and write $L_n u=z^2u''+zu'+(z^2-n^2)u$. Let $u_1(z)=z^n\sum_{k\ge0}a_kz^k$ solve $L_nu_1=0$, with the Taylor series convergent on a disk about $0$, $a_0=1$, and $a_k=0$ for $k<0$. On that disk with the nonpositive real axis removed, take $\log z$ to be the principal logarithm. Then

$$L_n\bigl((\log z)u_1(z)\bigr)=2zu_1'(z)=2z^{-n}\sum_{j\ge0}(j-n)a_{j-2n}z^j.$$

## Proof

The product rule gives

$$\bigl((\log z)u_1\bigr)'=(\log z)u_1'+\frac{u_1}{z},\qquad \bigl((\log z)u_1\bigr)''=(\log z)u_1''+\frac{2u_1'}{z}-\frac{u_1}{z^2}.$$

In $L_n$, the terms containing $\log z$ sum to $(\log z)L_nu_1=0$. The term $-u_1$ from the second derivative cancels the term $u_1$ from the first derivative, leaving $2zu_1'$. Termwise differentiation gives $2zu_1'=2\sum_{k\ge0}(k+n)a_kz^{n+k}$. Set $j=k+2n$ and use the zero convention for $a_{j-2n}$ to start the sum at $j=0$.

## Depends on

- [Bessel’s differential equation](../bessel-differential-equation.md)

## Proof depends on

- [Termwise differentiation of locally normally convergent holomorphic series](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=127), AMS Graduate Studies in Mathematics 140, §4.2, p. 116, (4.23); p. 121, (4.51); pp. 122–123, (4.59)–(4.60) and (4.67)–(4.68).
