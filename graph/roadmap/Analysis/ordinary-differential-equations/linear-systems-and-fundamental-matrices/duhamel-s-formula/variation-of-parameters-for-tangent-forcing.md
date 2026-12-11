# Variation of parameters for tangent forcing

On a nonempty open interval where $\cos x\ne0$, consider the real equation $y''+y=\tan x$. The usual trial for undetermined coefficients, formed from the forcing function and its derivatives, does not close after finitely many differentiations: no new derivative of tangent is a constant linear combination of its predecessors. This is not the problem of a trial term duplicating a homogeneous solution.

Instead, varying the coefficients of $\cos x$ and $\sin x$ gives the general solution on the interval:

$$
y(x)=C_1\cos x+C_2\sin x-\cos x\,\log|\sec x+\tan x|,\qquad C_1,C_2\in\mathbb R.
$$

Here $\sec x=1/\cos x$. The final term alone is a particular solution.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): primes denote differentiation on the interval.
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md): linear combinations of the forcing derivatives use real constant coefficients.
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof sketch

Write $y_p=a(x)\cos x+b(x)\sin x$. Choose $a'\cos x+b'\sin x=0$ so that $y_p'=-a\sin x+b\cos x$. The equation for $y_p''+y_p$ then gives a second relation:

$$
-a'\sin x+b'\cos x=\tan x.
$$

The coefficient matrix has determinant $\cos^2 x+\sin^2 x=1$. Eliminating gives $b'=\sin x$ and $a'=-\sin^2 x/\cos x=\cos x-\sec x$. For a particular solution choose the primitives $b=-\cos x$ and $a=\sin x-\log|\sec x+\tan x|$. The two $\sin x\cos x$ terms cancel on substitution. Adding the complementary solution $C_1\cos x+C_2\sin x$ gives the stated family.

## Proof depends on

- [Testing independence of solutions at one point](../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/independence-of-solutions-from-one-wronskian.md): the determinant for the two homogeneous solutions $\cos x,\sin x$ is one.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the two computed primitives recover the varying coefficients up to constants, which belong to the complementary solution.

## Expansion

Supply the independence of successive tangent derivatives asserted on p. 107 and the secant antiderivative used on p. 109, both on intervals avoiding zeros of cosine.

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6, version 6.12 (December 11, 2026), [§2.5.3, failure of the derivative-based trial for tangent, printed p. 107](https://www.jirka.org/diffyqs/diffyqs.pdf#page=107), [variation of the two coefficients, p. 108](https://www.jirka.org/diffyqs/diffyqs.pdf#page=108), and [their integration and the general solution, p. 109](https://www.jirka.org/diffyqs/diffyqs.pdf#page=109).
