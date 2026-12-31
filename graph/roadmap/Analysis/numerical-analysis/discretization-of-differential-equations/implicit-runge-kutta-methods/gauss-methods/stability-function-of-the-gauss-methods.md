# Stability function of the Gauss methods

Let $R$ be the [stability function](../stability-function-of-a-runge-kutta-method.md) of the $s$-stage [Gauss method](gauss-method.md) with matrix $A$, and put

$$
N_s(z)=\sum_{k=0}^s\frac{(2s-k)!\,s!}{(2s)!\,k!\,(s-k)!}\,z^k .
$$

Then $N_s(-z)\,R(z)=N_s(z)$ for every $z\in\mathbb C$ with $\det(I-zA)\ne0$. So $R$ is the $(s,s)$ Padé approximant of the exponential function. For $s=1$ and $s=2$ this gives

$$
R(z)=\frac{1+z/2}{1-z/2}\qquad\text{and}\qquad R(z)=\frac{1+z/2+z^2/12}{1-z/2+z^2/12}.
$$

## Depends on

- [Gauss method](gauss-method.md)
- [Runge–Kutta steps on the test equation multiply by a rational stability function](../stability-function-of-a-runge-kutta-method.md)

## Proof depends on

- [Order and A-stability of the Gauss methods](order-and-a-stability-of-the-gauss-methods.md): the method has order $2s$.
- [The stability function of a method of order p approximates the exponential](stability-function-of-a-method-of-order-p.md)
- [Runge–Kutta steps on the test equation multiply by a rational stability function](../stability-function-of-a-runge-kutta-method.md): item 2 gives a polynomial numerator of degree at most $s$ over $Q(z)=\det(I-zA)$.
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md): $Q(0)=1$ and each summand is a product of $s$ affine factors.
- [A polynomial as a continuous function](../../../../../Topology/function-spaces/polynomial-functions-as-continuous-functions/a-polynomial-as-a-continuous-function.md)
- [Normalized polynomial pair for diagonal exponential contact](normalized-polynomial-pair-for-diagonal-exponential-contact.md)
- [Diagonal Padé approximants of the exponential function](../../../../approximation-theory/diagonal-pade-approximants-of-the-exponential.md): item 2 identifies the rational function.

## Expansion

Check the statement against the source credited below, with an exact theorem and page. The determinant denominator and its polynomial numerator have degree at most $s$ before cancellation. Order $2s$ gives contact through degree $2s$. Use the normalized pair to identify the determinant itself as $N_s(-z)$ and the numerator as $N_s(z)$, both of degree $s$.

## Related topics

- [Runge–Kutta methods preserving quadratic invariants](../../geometric-numerical-integration/runge-kutta-methods-preserving-quadratic-invariants.md): the Gauss methods are among them.

## Sources

The main result is derived here. The following source is credited for the subject only.

- E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and Differential-Algebraic Problems*, 2nd edition, Springer, 1996, Section IV.5, on the stability functions of the Gauss methods (not read; unverified).
