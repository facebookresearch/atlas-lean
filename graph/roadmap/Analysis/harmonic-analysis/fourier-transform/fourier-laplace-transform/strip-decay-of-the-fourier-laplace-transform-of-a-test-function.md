# Decay on horizontal strips of the Fourier–Laplace transform of a test function

Let $\phi:\mathbb R\to\mathbb C$ be twice continuously differentiable with support in $[-R,R]$ for some $R>0$; every smooth compactly supported function qualifies. Then

$$
H(z)=\frac1{\sqrt{2\pi}}\int_{\mathbb R}\phi(x)e^{ixz}\,dx
$$

is an entire function, and for every $K\ge0$ there is a constant $C$ such that $|H(z)|\le C/(1+|z|^2)$ whenever $|\operatorname{Im}z|\le K$. In particular $|H(\xi-i\eta)|\le C/(1+\xi^2)$ for all real $\xi$ and $|\eta|\le K$.

## Depends on

- [Fourier–Laplace transform](fourier-laplace.md): $H(z)$ is $(2\pi)^{-1/2}$ times the transform of $\phi$ at $-z/(2\pi)$.
- [Holomorphic function](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [The Fourier–Laplace transform of an integrable compactly supported function is entire](differentiable-fourier-laplace.md): $H$ is entire.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the boundary-free integrations by parts on $[-R,R]$.
- [Derivative of a product of functions with values in a normed algebra](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): the derivative of $\phi(x)e^{ixz}$ in $x$.
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): the derivative of the exponential.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the derivative of $x\mapsto e^{ixz}$.
- [Modulus of the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md): $|e^{ixz}|=e^{-x\operatorname{Im}z}$.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): the norm estimate for a Bochner integral.

## Expansion

- Formalize the strip decay of the Fourier–Laplace transform of a test function.

## Sources

- The result is derived here.
