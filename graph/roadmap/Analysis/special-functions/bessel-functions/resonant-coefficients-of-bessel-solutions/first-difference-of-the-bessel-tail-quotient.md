# First difference of the Bessel tail quotient

**Lemma (Teschl, §4.2, pp. 123–124, (4.63)–(4.65) and (4.67)–(4.72); Problem 4.9, pp. 126–127).** Let $n$ be a positive integer and let $a_{2j}=(-1)^j n!/[4^j j!(n+j)!]$ for $j\ge 0$, so the normalized regular solution is $u_1(z)=z^n\sum_{j\ge 0}a_{2j}z^{2j}$. Write the normalized logarithmic companion as $u_2(z)=z^{-n}\sum_{m\ge 0}b_mz^m+c\log(z)u_1(z)$, with $b_0=1$ and logarithmic multiplier $c$. Define $q_j=b_{2n+2j}/a_{2j}$ for $j\ge 0$. Then for each $j\ge 1$,

$$q_j-q_{j-1}=-\frac{c}{2}\frac{2j+n}{j(j+n)}.$$

**Proof.** At step $j\ge 1$, the even-tail recurrence (4.71) reads

$$4j(j+n)b_{2n+2j}+b_{2n+2j-2}=-2c(2j+n)a_{2j}.$$

The regular-solution recurrence (4.63) gives $a_{2j-2}=-4j(j+n)a_{2j}$. Thus replacing the two tail coefficients with $a_{2j}q_j$ and $a_{2j-2}q_{j-1}$ turns the left side into $4j(j+n)a_{2j}(q_j-q_{j-1})$. This factor multiplying the difference is nonzero by the explicit formula for $a_{2j}$, so division gives the claim.

## Depends on

- [Normalization of the logarithmic Bessel companion](normalization-of-the-logarithmic-bessel-companion.md)

## Proof depends on

- [Recurrence for the logarithmic companion](recurrence-for-the-logarithmic-companion.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=135), AMS GSM 140, §4.2, pp. 123–124, (4.63)–(4.65) and (4.67)–(4.72); Problem 4.9, pp. 126–127, for the first-order variation-of-constants method.
