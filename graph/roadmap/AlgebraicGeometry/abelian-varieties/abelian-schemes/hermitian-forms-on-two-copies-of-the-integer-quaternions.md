# Hermitian forms on two copies of the integer quaternions

Write $N$ for the Hamilton quaternions with integer coordinates in the basis
$1,i,j,k$, with $i^2=j^2=-1$ and $ij=-ji=k$. Conjugation fixes the first
coordinate and negates the other three. Give $N^2$ componentwise **right**
scalar multiplication.

A Hermitian form is a map $H:N^2\times N^2\to N$ additive in each argument
and satisfying, for $x,y\in N^2$ and $r,s\in N$,

$$
H(xr,ys)=\bar r H(x,y)s,\qquad H(y,x)=\overline{H(x,y)}.
$$

For $a,c\in\mathbb Z$ and $b\in N$, the convention for the form with diagonal
entries $a,c$ and upper right entry $b$ is

$$
H_{a,b,c}(x,y)=\bar x_1(ay_1+by_2)+\bar x_2(\bar b y_1+cy_2).
$$

Its real part means the coefficient of $1$, with no factor of two.

## Depends on

- [Quaternion conjugation in coordinates](../../../Algebra/associative-algebras/splitting-of-quaternion-algebras/conjugation-in-coordinates.md): specialize the three parameters to $(-1,0,-1)$ over $\mathbb Z$.

## Proof depends on

- [Quaternion conjugation identifies the algebra with its opposite](../../../Algebra/associative-algebras/splitting-of-quaternion-algebras/conjugation-to-the-opposite-algebra.md): conjugation reverses the order of multiplication.

## Expansion

Compare the right-module convention and the normalization of the real part
with the cited construction.

## Sources

- L. Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129 (1985), IX, 1.6, p. 207, for the application.
