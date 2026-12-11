# Smoothness and derivatives of a distribution convolved with a test function

Let $T\in\mathcal D'(\mathbb R^n)$ and let $\varphi$ be a complex-valued smooth function with compact support in $\mathbb R^n$. The function $x\mapsto(T*\varphi)(x)$ is smooth. For every multi-index $\alpha\in\mathbb N_0^n$,

$$
 \partial^\alpha(T*\varphi)=(\partial^\alpha T)*\varphi=T*(\partial^\alpha\varphi).
$$

On the left the derivative is classical; in the middle term it is the distributional derivative of $T$, the distribution with $\langle\partial^\alpha T,\psi\rangle=(-1)^{|\alpha|}\langle T,\partial^\alpha\psi\rangle$ for every $\psi\in C_c^\infty(\mathbb R^n;\mathbb C)$.

## Depends on

- [Convolution of a distribution with a compactly supported test function](convolution-of-a-distribution-with-a-test-function.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Mixed Partial](../spaces-of-test-functions/mixed-partial.md)

## Proof depends on

- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md): control every derivative on a common compact set for nearby translates.
- [Affine precomposition of a test function](../test-function-pullbacks/affine-precomp.md)
- [The full derivative of a distribution](../distributional-derivatives/exists-fderiv-distribution.md): the minus sign in a distributional directional derivative cancels the sign from differentiating the reflected kernel.

## Expansion

Attach convergence of the translated-kernel difference quotients in the test-function topology used to differentiate the pairing in Driver’s proof of Theorem 35.3, (35.8), pp. 763–765.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part I](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=777), UC San Diego lecture notes, June 9, 2003, §35.1, Theorem 35.3, case 2, p. 763, and its derivative argument, pp. 763–765; §34.2, Definition 34.8, p. 728 (distributional derivative).
