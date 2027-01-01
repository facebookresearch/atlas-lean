# Imaginary part of a positive point mass transform

Let $t,c\in\mathbb R$ with $c>0$ and set $H(z)=c/(t-z)$ for $z\ne t$. For real $x,y$ with $x+iy\ne t$,

$$
\operatorname{Im}H(x+iy)=\frac{cy}{(t-x)^2+y^2}.
$$

In particular $H$ is a Herglotz function in the closed-target convention, with strictly positive imaginary part throughout the open upper half-plane, and $y\operatorname{Im}H(t+iy)=c$ for $y>0$.

## Depends on

- [Herglotz functions with the closed upper half-plane as target](herglotz-functions-with-closed-target.md)
- Real and imaginary parts in the coordinates $z=x+iy$.

## Proof depends on

- A quotient of holomorphic functions is holomorphic where its denominator is nonzero.
- For $u\ne0$ one has $1/u=\bar u/|u|^2$, with $|u|^2=(\operatorname{Re}u)^2+(\operatorname{Im}u)^2$.

## Expansion

Check the order of subtraction in the source kernel. Multiply by the conjugate of $t-z$ and then specialize to $x=t$.

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, second edition, AMS, 2014, for the Herglotz function setting. The point mass identity follows by complex division.
