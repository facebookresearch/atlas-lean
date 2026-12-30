# Complex-valued solutions of y'' = −k²y on an open interval

Let $I\subseteq\mathbb R$ be a nonempty open interval, let $k\in\mathbb C$, and let $y:I\to\mathbb C$ be twice differentiable with

$$
y''(x)=-k^2y(x)\qquad(x\in I).
$$

1. If $k\ne0$, there are unique $A,B\in\mathbb C$ with $y(x)=A\cos(kx)+B\sin(kx)$ for all $x\in I$, and unique $P,Q\in\mathbb C$ with $y(x)=Pe^{ikx}+Qe^{-ikx}$ for all $x\in I$.
2. If $k=0$, there are unique $A,B\in\mathbb C$ with $y(x)=A+Bx$ for all $x\in I$.
3. Conversely, all these functions solve the equation.

In particular, for $k\ne0$ the functions $e^{ikx}$ and $e^{-ikx}$ are linearly independent over $\mathbb C$ on $I$: if $Pe^{ikx}+Qe^{-ikx}=0$ for all $x\in I$, then $P=Q=0$.

## Depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Complex sine](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-sine.md) and [complex cosine](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-cosine.md)

## Proof depends on

- [Complex derivative of sine](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-sine.md) and [of cosine](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-cosine.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md), for $x\mapsto e^{ikx}$ and the other compositions
- [Zero derivative within a closed interval gives a constant function](eq-of-has-deriv-within-at-zero.md), applied to the real and the imaginary part
- [Sum of squares of complex sine and cosine](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/sum-of-squares-of-complex-sine-and-cosine.md), for the uniqueness of $A$ and $B$

## Expansion

- Source check: compare with a textbook on ordinary differential equations, with an exact place.

## Sources

- V. Ivrii, *Partial Differential Equations*, University of Toronto APM346, snapshot of 7 June 2021, <https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf>, Section 4.1, for the separated solutions of the wave equation, as background. The statement in this form and its proof are derived here.
