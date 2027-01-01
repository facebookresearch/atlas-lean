# Hyperbolic basis for the negative eigenvalue equation

Let $L,\gamma>0$ and $u\in C^2([-L,L];\mathbb R)$. Then $u''=\gamma^2u$ on $(-L,L)$ if and only if there are real numbers $A,B$ such that

$$
u(x)=A\cosh(\gamma x)+B\sinh(\gamma x)\qquad(-L\le x\le L).
$$

The coefficients are unique: $A=u(0)$ and $B=u'(0)/\gamma$. Here $\cosh t=(e^t+e^{-t})/2$ and $\sinh t=(e^t-e^{-t})/2$ for real $t$.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Hyperbolic cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-cosine.md) on real arguments
- [Hyperbolic sine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-sine.md) on real arguments

## Proof depends on

- [Chain rule in one variable](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Derivative of a product in a normed algebra](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- The real hyperbolic derivatives and identity $\cosh^2 t-\sinh^2 t=1$ (`Real.hasDerivAt_cosh`, `Real.hasDerivAt_sinh`, `Real.cosh_sq_sub_sinh_sq` in Mathlib).

## Expansion

Separate the verification of the two solutions and their initial data from the uniqueness of a solution with prescribed value and derivative at zero. The equation is imposed only in the interior.

## Sources

- Source: Victor Ivrii, *Partial Differential Equations* (University of Toronto APM346, snapshot of 7 June 2021, proof of Proposition 4.1.1, p. 129, for the characteristic-exponential solution, and Example 4.2.7, p. 136, for the hyperbolic ansatz) (not read; unverified). The unique parametrisation by initial data on the closed interval, with the equation imposed only in the interior, is derived here.
