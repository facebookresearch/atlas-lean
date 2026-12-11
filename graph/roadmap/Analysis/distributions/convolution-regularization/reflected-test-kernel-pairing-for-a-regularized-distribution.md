# Testing a regularized distribution with the reflected kernel

For $T\in\mathcal D'(\mathbb R^n)$ and $\varphi,\psi\in C_c^\infty(\mathbb R^n;\mathbb C)$, let $\check\varphi(z)=\varphi(-z)$. Then

$$
 \int_{\mathbb R^n}(T*\varphi)(x)\,\psi(x)\,dx
       =\langle T,\check\varphi*\psi\rangle,
 \qquad (\check\varphi*\psi)(y)=\int_{\mathbb R^n}\varphi(x-y)\,\psi(x)\,dx.
$$

The pairing is complex bilinear: reflection does not conjugate the kernel.

## Depends on

- [Convolution of a distribution with a compactly supported test function](convolution-of-a-distribution-with-a-test-function.md)
- [Affine precomposition of a test function](../test-function-pullbacks/affine-precomp.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Smoothness and derivatives of a distribution convolved with a test function](smoothness-and-derivatives-of-a-test-function-regularization.md)
- [Smooth partitions of unity subordinate to a finite open cover](../test-function-partition-of-unity.md): localize in the variable tested against $\psi$.
- [Tensor product of distributions](../oscillatory-integrals-and-kernels/tensor-product-of-distributions.md): interchange the two test pairings after localization.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part I](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=777), UC San Diego lecture notes, June 9, 2003, §35.1, Theorem 35.4, (35.10)–(35.11), printed p. 765 and the compact-test proof on p. 766; distributional Fubini, Theorem 35.2, pp. 761–762.
