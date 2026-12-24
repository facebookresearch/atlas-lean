# Boundary atom in the derivative of a zero extension

Let $u$ be continuously differentiable on $[0,\infty)$, with right trace $u(0+)$. For a function on the half-line, write $E$ for extension by zero to the negative half-line, regarded as a locally integrable distribution on $\mathbb R$. Then

$$D(Eu)=E(u')+u(0+)\,\delta_0,$$

where $\delta_0(\varphi)=\varphi(0)$. Thus extension by zero commutes with the first derivative exactly when the right trace vanishes. Changing the assigned value of $Eu$ at the single point $0$ does not change the distribution or its derivative.

## Depends on

- [The full derivative of a distribution](exists-fderiv-distribution.md): the derivative acts by transferring one derivative to the test function with a minus sign.
- [Test function on an open set](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): test on a smooth function compactly supported on the whole line; its value at zero need not vanish.
- [Delta distribution](../tempered-distributions/definitions-and-examples/delta-distribution.md): evaluation at $0$; restricted to compactly supported smooth tests, it is the point mass $\delta_0$ used here.

## Proof depends on

- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate the derivative of $u\varphi$ from zero to a point beyond the support of $\varphi$. The upper endpoint contributes zero, while the lower endpoint contributes $+u(0+)\varphi(0)$ to $-\int_0^\infty u\varphi^\prime$.
- [Smooth partitions of unity subordinate to a finite open cover](../test-function-partition-of-unity.md): a smooth cutoff equal to one near zero tests whether the coefficient of the point mass is zero.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=203), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 5.2.B, “Laplace transform,” (5.2.B.10), p. 193. For the test-function conventions see §11.1, (11.1.5) and Example 11.1.1, p. 332, and (11.1.9), p. 334. The displayed boundary-atom identity precedes the later exercise about a general jump.
