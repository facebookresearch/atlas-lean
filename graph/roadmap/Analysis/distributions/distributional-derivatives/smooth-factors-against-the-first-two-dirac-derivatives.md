# A smooth factor times the first two derivatives of a Dirac mass

Fix $a\in\mathbb R$ and a smooth real function $g$ on the line. Let $\delta_a$ act on smooth compactly supported real tests by $\delta_a(\varphi)=\varphi(a)$, and multiply a distribution $T$ by $g$ through $(gT)(\varphi)=T(g\varphi)$. Then the following identities hold as distributions:

$$g\delta_a'=g(a)\delta_a'-g'(a)\delta_a,$$

$$g\delta_a''=g(a)\delta_a''-2g'(a)\delta_a'+g''(a)\delta_a.$$

Only the derivatives of $g$ through the indicated order at $a$ enter. In contrast to multiplication of $\delta_a$ itself, replacing the smooth factor by its value at $a$ generally changes either product.

## Depends on

- [Test function on an open set](../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): for every such test $\varphi$, $g\varphi$ is again smooth and has support contained in that of $\varphi$.

## Proof depends on

- [The full derivative of a distribution](exists-fderiv-distribution.md): in the positive unit direction on the line the derivative is $T^\prime(\varphi)=-T(\varphi^\prime)$. Thus $(g\delta_a^\prime)(\varphi)=-(g\varphi)^\prime(a)=-g(a)\varphi^\prime(a)-g^\prime(a)\varphi(a)$. Applying the derivative rule twice gives $(g\delta_a^{\prime\prime})(\varphi)=(g\varphi)^{\prime\prime}(a)=g(a)\varphi^{\prime\prime}(a)+2g^\prime(a)\varphi^\prime(a)+g^{\prime\prime}(a)\varphi(a)$. Replacing $\varphi^\prime(a)$ by $-\delta_a^\prime(\varphi)$ yields the negative middle coefficient.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=344), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.1.3, Definition 11.1.8, (11.1.9), Exercise 11.1.4(b), and Definition 11.1.9, (11.1.10), p. 334. Computing the two products is posed as an exercise in Exercise 11.1.5(c), p. 334. The Dirac distribution and its translate are introduced in Example 11.1.1, p. 332, and Exercise 11.1.2(b), p. 333.
