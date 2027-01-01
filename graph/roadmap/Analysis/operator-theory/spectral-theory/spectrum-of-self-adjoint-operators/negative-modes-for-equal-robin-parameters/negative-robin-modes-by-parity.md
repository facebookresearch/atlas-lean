# Negative Robin modes by parity

Let $L>0$ and $\alpha\in\mathbb R$. The equal-parameter Robin conditions on $[-L,L]$ are

$$
u'(-L)=\alpha u(-L),\qquad u'(L)=-\alpha u(L),
$$

with one-sided derivatives in the increasing coordinate. For $\gamma>0$ put $\lambda=-\gamma^2$ and $z=\gamma L$. Let $u\in C^2([-L,L];\mathbb R)$ solve $-u''=\lambda u$ on $(-L,L)$, and write $u(x)=A\cosh(\gamma x)+B\sinh(\gamma x)$ with $A,B\in\mathbb R$.

- It is an even Robin eigenfunction if and only if $B=0$, $A\ne0$ and $-\alpha L=z\tanh z$.
- It is an odd Robin eigenfunction if and only if $A=0$, $B\ne0$ and $-\alpha L=z\coth z$.

Here $\tanh z=\sinh z/\cosh z$ and $\coth z=\cosh z/\sinh z$. Each positive root $z$ gives the indicated mode with $\gamma=z/L$ and eigenvalue $-(z/L)^2$.

## Depends on

- [Robin eigenfunctions on a centered interval](robin-eigenfunctions-on-a-centered-interval.md)
- [Hyperbolic basis for the negative eigenvalue equation](hyperbolic-basis-for-the-negative-eigenvalue-equation.md)
- [Hyperbolic tangent](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-tangent.md) on positive real arguments
- [Hyperbolic cotangent](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-cotangent-as-a-quotient.md) on positive real arguments

## Proof depends on

- [Reflection reduction for equal Robin parameters](reflection-reduction-for-equal-robin-parameters.md)
- [Chain rule in one variable](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- The real hyperbolic derivatives, parity and positivity on positive arguments (`Real.hasDerivAt_cosh`, `Real.hasDerivAt_sinh`, `Real.cosh_neg`, `Real.sinh_neg`, `Real.cosh_pos`, `Real.sinh_pos_iff` in Mathlib).

## Expansion

Separate the conditions at zero for each parity from the endpoint test at $L$. Include nonvanishing of the denominators for $z>0$ and the converse check at both endpoints for each positive root.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=178), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 4.A, p. 168, negative eigenfunctions and scalar equations (4.A.36)–(4.A.37) after the half-interval problems (4.A.30)–(4.A.35); the hyperbolic ansatz is used in Example 4.2.7, p. 136; for the characteristic-exponential solution of the same constant-coefficient ODE see the proof of Proposition 4.1.1, p. 129.
