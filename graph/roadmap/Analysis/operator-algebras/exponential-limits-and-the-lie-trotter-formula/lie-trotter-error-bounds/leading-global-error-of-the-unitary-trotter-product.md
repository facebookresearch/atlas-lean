# The leading global error of a unitary Lie–Trotter product

Let $A,B$ be bounded self-adjoint operators on a nonzero separable complex Hilbert space. Fix $t\in\mathbb R$, let $U(t)=e^{it(A+B)}$, and put $P(h)=e^{ihA}e^{ihB}$ in this order. With $[X,Y]=XY-YX$, one has, in operator norm,

$$
 P(t/n)^n-U(t)=\frac{it}{2n}[A,U(t)]+O(n^{-2})\qquad(n\to\infty).
$$

In particular $n\|P(t/n)^n-U(t)\|\to |t|\,\|[A,U(t)]\|/2$. At a fixed nonzero time the global error is $O(n^{-2})$ exactly when $A$ commutes with $U(t)$; commutation of $A$ with $B$ is not necessary. The error constant may depend on $t$, $A$ and $B$.

## Depends on

- [Lie-Trotter step](trotter-step.md): a first-order product uses one exponential of each summand per step. The displayed $P$ fixes the sign and order here; in the linked matrix convention it corresponds to interchanging the summands and reversing the sign of time.

## Proof depends on

- [The unitary exponential of a self-adjoint operator](../../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md): for real $h$ the factors and the exact step are unitary. Put $X=iA$, $Y=iB$ and $S(h)=e^{hX/2}e^{hY}e^{hX/2}$. Multiplication gives the exact identity $P(h)^n=e^{hX/2}S(h)^ne^{-hX/2}$. The norm power series in each symmetric factor has remainder $O(|h|^3)$ after degree two, by the corresponding scalar absolute series for the bounded operators. Multiplication gives linear term $h(X+Y)$ and quadratic term $h^2(X^2+XY+YX+Y^2)/2$, the terms of $U(h)$ through degree two. Thus $\|S(h)-U(h)\|=O(|h|^3)$.
- [Telescoping estimate for differences of powers in a normed ring](../norm-pow-sub-pow-le.md): since the two norms are one, the telescoping estimate gives $\|S(t/n)^n-U(t)\|\le n\|S(t/n)-U(t/n)\|=O(n^{-2})$. Conjugation by $e^{itA/(2n)}$ preserves this bound.
- [First-order Taylor remainder bound for the exponential](../norm-exp-sub-one-sub-id-le.md): expanding the two conjugating factors as $I\mathbin{\pm}itA/(2n)+O(n^{-2})$ therefore gives the stated commutator with $U(t)$ and the norm limit. A nonzero coefficient rules out $O(n^{-2})$, while a zero coefficient gives precisely that upper bound. For example on $\mathbb C^2$ let $A$ interchange the two coordinate vectors, set $D=\operatorname{diag}(0,2\pi)$ and $B=D-A$. Then $[A,B]=[A,D]\ne0$, but $U(1)=I$, so the error is $O(n^{-2})$ at $t=1$.

## Related topics

- [Error bound for the r-step Lie–Trotter product](norm-trotter-step-pow-sub-exp-le.md): bounds the full matrix error by the size of the generator commutator, without identifying the leading fixed-time coefficient.
- [Local error of Lie and Strang splitting](../../../numerical-analysis/operator-splitting/local-error-of-lie-and-strang-splitting.md): gives the local commutator and grid error orders for real matrices.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=167), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.3, Theorem 5.11, (5.28), printed pp. 155–156, gives strong convergence of the ordered unitary product for self-adjoint summands with self-adjoint sum. The leading operator-norm error, the cancellation criterion at a fixed time, and the noncommuting example are deductions here under the additional boundedness hypothesis.
