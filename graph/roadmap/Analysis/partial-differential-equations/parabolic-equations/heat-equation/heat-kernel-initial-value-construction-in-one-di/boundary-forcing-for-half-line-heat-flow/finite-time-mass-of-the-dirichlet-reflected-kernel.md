# Finite-time mass of the Dirichlet reflected kernel

Let $k>0$, $s>0$ and $y\ge0$, and let $G_D(x,y,s)=H(x-y,s)-H(x+y,s)$ be the Dirichlet reflected kernel, with $H(z,s)=(4\pi ks)^{-1/2}\exp(-z^2/(4ks))$. Then $x\mapsto G_D(x,y,s)$ is integrable on $(0,\infty)$ and

$$
\int_0^\infty G_D(x,y,s)\,dx=1-\operatorname{erfc}\!\left(\frac{y}{2\sqrt{ks}}\right).
$$

## Depends on

- [Reflected heat kernels on the positive half-line](reflected-heat-kernels-on-the-positive-half-line.md): the reflected kernels.
- [Complementary error function](../../fick-diffusion/erfc.md): the complementary error function.

## Proof depends on

- [The Gaussian conserves total mass](../../fick-diffusion/gauss-mass.md): the Gaussian has total mass one.
- [Gauss nonneg](../../fick-diffusion/gauss-nonneg.md): the Gaussian is nonnegative.
- [Invariance of the Bochner integral under $x \mapsto g - x$](../../../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/integral-sub-left-eq-self.md): invariance of the line integral under $z\mapsto-z$.
- [Change of variables on an injective differentiable image](../../../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): the affine substitutions $z=x\mp y$ and $z=2\sqrt{{ks}}\,v$.
- [Tail integral form of the complementary error function](../../fick-diffusion/erfc-tail.md): $\operatorname{{erfc}}$ as a tail integral of $e^{{-v^2}}$.
- [Additivity of the integral of integrable functions](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): additivity of the integral.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
