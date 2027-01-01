# Recovering a bounded self-adjoint generator from two sampled transition operators

Fix the two sampling times $1$ and $\varphi=(1+\sqrt5)/2$. On a nonzero complex Hilbert space $H$, a bounded self-adjoint parameter is a bounded linear operator $A$ on $H$ with $A^\dagger=A$, and its transition operator at real time $t$ is $U_A(t)=e^{-itA}=\sum_{n\ge0}(-itA)^n/n!$, the sum of the norm-convergent exponential series. All norms are operator norms on $H$. Measure the discrepancy between the two sampled systems by

$$
 d(A,B)=\max\{\|U_A(1)-U_B(1)\|,\ \|U_A(\varphi)-U_B(\varphi)\|\}.
$$

Let $L_H(R)$ be the least constant in $\|A-B\|\le L_H(R)d(A,B)$ for all bounded self-adjoint $A,B$ on $H$ with $\|A\|,\|B\|\le R$. For every $R\ge\pi$,

$$
 \frac{R^2}{4\pi^2}\ \le\ L_H(R)\ \le\ 8\varphi^3 R^2.
$$

Both constants are absolute for these two clocks: they do not depend on $R$, $H$, the operators, or the discrepancy. The upper bound does not assume that $A$ and $B$ commute. The lower bound already holds for scalar multiples of the identity. Thus the samples identify every bounded self-adjoint $A$, but the quadratic order of the inverse Lipschitz constant on an expanding norm ball cannot be improved. This compares two systems through their full transition operators, not observations of a single initial state.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Norm of the exponential is bounded by the exponential of the norm](../../../operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/norm-exp-le-exp-norm.md)
- [Zero-order-hold sampling of a linear time-invariant system](zero-order-hold-sampled-system.md)

## Proof depends on

- [First-order Taylor remainder bound for the exponential](../../../operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/norm-exp-sub-one-sub-id-le.md)
- [Duhamel's formula (variation of constants)](../../../ordinary-differential-equations/duhamel-variation-of-constants.md)
- [Fibonacci numbers divided by the golden ratio](../../../../Combinatorics/ramsey-theory/van-der-waerden-theorems/accessible-sets-and-diffsequences/fib-div-golden-ratio-sub-fib.md)
- [Telescoping estimate for differences of powers in a normed ring](../../../operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/norm-pow-sub-pow-le.md)

## Expansion

A good expansion links:

- For bounded self-adjoint $A$, $t\mapsto U_A(t)$ is a norm-differentiable group of unitaries with derivative $-iAU_A(t)$, and $\|U_A(s)-I\|\le|s|\,\|A\|$; no page yet. Related: [Norm of the exponential is bounded by the exponential of the norm](../../../operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/norm-exp-le-exp-norm.md) and [First-order Taylor remainder bound for the exponential](../../../operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/norm-exp-sub-one-sub-id-le.md).
- Short-time inverse estimate $\|U_A(\tau)-U_B(\tau)\|\ge|\tau|(1-|\tau|R)\|A-B\|$ for $\|A\|,\|B\|\le R$, without commutation; no page yet. Related: [Duhamel's formula (variation of constants)](../../../ordinary-differential-equations/duhamel-variation-of-constants.md).
- The bound $F_k\le\varphi^{k-1}$ for Fibonacci numbers; no page yet.
- The identity $F_k\varphi-F_{k+1}=(-1)^{k+1}\varphi^{-k}$, in an equivalent form: [Fibonacci numbers divided by the golden ratio](../../../../Combinatorics/ramsey-theory/van-der-waerden-theorems/accessible-sets-and-diffsequences/fib-div-golden-ratio-sub-fib.md).
- [Telescoping estimate for differences of powers in a normed ring](../../../operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/norm-pow-sub-pow-le.md), for powers of unitaries.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=157), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.1, Theorem 5.1(i), printed pp. 145–146, for the convention of writing the one-parameter unitary group of a self-adjoint operator $A$ as $e^{-itA}$. The main result is derived here.
