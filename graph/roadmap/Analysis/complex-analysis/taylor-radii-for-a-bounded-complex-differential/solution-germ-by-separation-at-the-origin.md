# Separated solution of the root equation

For the root field with $M,\delta>0$ and $m>1$, put

$$a_m=\frac{m\,2^{1/m}}{m-1}\frac{\delta}{M},\qquad p_m=\frac{m}{m-1}.$$

The holomorphic solution germ with $w(0)=0$ is

$$w_m(z)=\delta\left[\left(1+\frac{z}{a_m}\right)^{p_m}-1\right].$$

The power is taken with the logarithm that is zero at $1$. The formula describes a germ: the original equation is asserted near $z=0$, where the values stay in the state disc.

## Depends on

- [A root field on the state disc](a-root-field-on-the-state-disc.md)
- [Holomorphic Germs](../several-complex-variables/rings-of-convergent-power-series/holomorphic-germs.md)
- [Principal value of a complex power](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-value-of-a-complex-power.md)

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Fundamental theorem of contour integration](../cauchy-theory/contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): apply to a primitive of the separated power in a neighborhood of $w=0$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): compose the primitive with the solution.
- [Derivative of a fixed complex power of a function](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/derivative-of-a-fixed-complex-power-of-a-function.md): differentiate the power of the affine state variable.
- [Adding exponents of a principal power](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/adding-exponents-of-a-principal-power.md): combine the powers of the same nonzero base when multiplying by the field.
- [Equal derivatives with a common initial value](../../calculus-in-normed-spaces/frechet-derivatives/equal-derivatives-with-a-common-initial-value.md): compare the primitive along a solution with the identity map at zero.
- [Iterating principal powers in the logarithm strip](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/iterating-principal-powers-without-changing-the-logarithm-branch.md): invert the separated power locally, respecting the half-open strip.

## Expansion

Give the normalized primitive of the reciprocal field in the state disc, with value zero at the origin. Check its derivative on the chosen branch. Fix the integration constant along a solution using the initial value, and justify both local power compositions in the logarithm strip. Verify that the displayed germ stays in the state disc on a sufficiently small time disc. The example gives the solution formula but not these intermediate calculations.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), author’s preliminary version of the book published as AMS Graduate Studies in Mathematics 140 (2012), §4.1, printed p. 113, the explicit separated solution and the value of $a_m$ in the second display of the example after (4.9).
- Mathlib, [`Complex.mul_cpow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Complex.lean#L191-L200 "Complex.mul_cpow"), for separating a positive scale factor when the arguments sum to a value in $(-\pi,\pi]$.
