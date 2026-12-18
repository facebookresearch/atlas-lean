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
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/real-logarithm/log.md)

## Proof sketch

Write $y_p=a(x)\cos x+b(x)\sin x$. Choose $a'\cos x+b'\sin x=0$ so that $y_p'=-a\sin x+b\cos x$. The equation for $y_p''+y_p$ then gives a second relation:

$$
-a'\sin x+b'\cos x=\tan x.
$$

The coefficient matrix has determinant $\cos^2 x+\sin^2 x=1$. Eliminating gives $b'=\sin x$ and $a'=-\sin^2 x/\cos x=\cos x-\sec x$. For a particular solution choose the primitives $b=-\cos x$ and $a=\sin x-\log|\sec x+\tan x|$. The two $\sin x\cos x$ terms cancel on substitution. Adding the complementary solution $C_1\cos x+C_2\sin x$ gives the stated family.

## Proof depends on

- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md): as an independent check of Lebl’s derivative obstruction, put $P_0(T)=T$ and $P_{j+1}(T)=(1+T^2)P_j'(T)$. The chain rule gives $(d/dx)^j\tan x=P_j(\tan x)$. These polynomials have successive degrees $1,2,\ldots$: if the leading term is $cT^d$, the next leading term is $dcT^{d+1}$. A nontrivial constant linear relation would yield a nonzero polynomial vanishing at infinitely many values of $\tan x$, since $(\tan x)'=1+\tan^2 x>0$ there.
- [Testing independence of solutions at one point](../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/independence-of-solutions-from-one-wronskian.md): for the ordered pair $\cos x,\sin x$ the Wronskian is one. For any solution, the resulting invertible matrix gives unique coefficient functions $a,b$ by matching both $y=a\cos x+b\sin x$ and $y'=-a\sin x+b\cos x$. Differentiating gives exactly the two equations in the calculation, so no solutions are lost.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): on the chosen interval, $w=\sec x+\tan x$ never vanishes because $w(\sec x-\tan x)=1$. Since $w'=\sec x\,w$, the real derivative of $\log|w|$ is $w'/w=\sec x$, including where $w<0$. This verifies the primitive for $a'$; integrating $b'=\sin x$ gives $-\cos x$, and the two integration constants give the complementary solution.

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6, version 6.12 (December 11, 2026), [§2.5.3, failure of the derivative-based trial for tangent, printed p. 107](https://www.jirka.org/diffyqs/diffyqs.pdf#page=107), [variation of the two coefficients, p. 108](https://www.jirka.org/diffyqs/diffyqs.pdf#page=108), and [their integration and the general solution, p. 109](https://www.jirka.org/diffyqs/diffyqs.pdf#page=109).
- Pinned Mathlib supplies the [real tangent derivative away from its poles](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/ArctanDeriv.lean#L26-L30), [differentiation of polynomial evaluation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Polynomial.lean#L66-L68), and the [real logarithm derivative at a nonzero argument](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean#L49-L54). These are inputs to the checks, not implementations of the forced ODE solution.
