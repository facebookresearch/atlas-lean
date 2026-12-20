# Complex Hessian of a defining function under a biholomorphic change

Let $f:V\to V'$ be a holomorphic bijection with holomorphic inverse between domains in $\mathbb C^n$, and let $r:V'\to\mathbb R$ be smooth with nonvanishing differential. Write $H_r=(r_{\bar z_j z_k})_{jk}$ for the complex Hessian and $D=Df(z)$ for the complex derivative matrix at $z\in V$. Then

$$H_{r\circ f}(z)=D^* H_r(f(z))D.$$

This formula concerns the mixed derivatives, not the pure holomorphic second derivatives of $r\circ f$. Here $D^*$ denotes the conjugate transpose of $D$.

## Depends on

- [Complex Hessian](../complex-hessian.md): that page puts the unbarred derivative in the row, with entries $r_{z_j\bar z_k}$. Here $H_r$ is its transpose, with entries $r_{\bar z_j z_k}$.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): apply the chain rule in coordinates to the composition.
- [Bar Deriv Along eq zero of differentiable At](../../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-eq-zero-of-differentiabl.md): each holomorphic coordinate has zero barred derivative in each source coordinate direction.
- [Leibniz rule for Wirtinger derivatives](../../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-fun-mul.md): differentiate the product of a pulled-back first derivative of $r$ and an entry of $Df$ in the mixed-derivative calculation.
- [Holomorphic functions of several variables are smooth](../../regularity-of-holomorphic-functions-of-several-v/cont-diff-on-infty-of-differentiable-on.md): holomorphy supplies the smoothness required to differentiate again.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §2.3, pp. 70–72, setup at the foot of p. 70, mixed-derivative calculation on p. 71 and matrix identity at the top of p. 72. See also Definition 1.4.1, p. 32, for biholomorphy.
