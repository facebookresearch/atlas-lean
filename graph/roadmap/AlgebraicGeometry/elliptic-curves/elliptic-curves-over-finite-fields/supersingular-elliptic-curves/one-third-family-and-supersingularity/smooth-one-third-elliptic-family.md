# The smooth locus and j-invariant of the one-third family

Let $k$ be any field. For $\lambda\in k$, let $E_{1/3}(\lambda)$ have the projective Weierstrass equation

$$F_\lambda(w,x,y)=wy^2+\lambda wxy+\lambda^2 w^2y-x^3=0.$$

The discriminant is $\lambda^8(\lambda-27)$. Thus the curve with origin $[w:x:y]=[0:0:1]$ is elliptic exactly for $\lambda\notin\{0,27\}$. On that locus its $j$-invariant is $\lambda(\lambda-24)^3/(\lambda-27)$.

Monks works in characteristic $p\ge5$; the general statement over an arbitrary field $k$ is derived here.

## Proof sketch

Homogenize the affine equation in $w$. The Deuring form has $a_1=\lambda$ and $a_3=\lambda^2$ and the other three coefficients zero. Its discriminant $a_3^3(a_1^3-27a_3)$ is the displayed power of $\lambda$ times $\lambda-27$. Also $b_2=\lambda^2$ and $b_4=\lambda^3$, so $c_4=b_2^2-24b_4=\lambda^3(\lambda-24)$. On the smooth locus, divide $c_4^3$ by the discriminant.

## Expansion

Statement prerequisites:

- [Deuring normal form](../../../weierstrass-equations-and-coordinates/level-three-modulus-and-the-deuring-form/deuring-curve.md)

## Sources

- Keenan Monks, *On supersingular elliptic curves and hypergeometric functions*, Involve **5** (2012), no. 1, 99–113, [published article](https://msp.org/involve/2012/5-1/involve-v5-n1-p11-p.pdf), §1, equation (1-2), p. 101; equation (3-1) and discriminant, p. 103; correct homogeneous equation in the proof of Theorem 1.1, p. 104.
