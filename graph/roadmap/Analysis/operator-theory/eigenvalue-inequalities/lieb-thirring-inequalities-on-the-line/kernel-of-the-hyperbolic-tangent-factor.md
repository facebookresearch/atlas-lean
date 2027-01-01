# Kernel of the hyperbolic tangent factor

Let $r>1$ and $u\in H^1(\mathbb R;\mathbb C)$. The equation

$$
u'(x)+\tanh(rx)u(x)=0
$$

holds almost everywhere if and only if $u(x)=c\,\operatorname{sech}(rx)^{1/r}$ almost everywhere for some $c\in\mathbb C$.

## Depends on

- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md): take first derivatives of real and imaginary parts.
- [Sobolev space](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): use order one and exponent two on the real line.

## Proof depends on

- [Whole-line mollification in the Sobolev norm](../../../distributions/distributional-derivatives/weak-differentiation-on-the-real-line/whole-line-mollification-in-the-sobolev-norm.md)
- [Fundamental theorem of calculus on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): apply to each real component of a smooth function.
- [Cauchy–Schwarz inequality](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

Divide smooth approximants by the positive profile on each compact interval. Show that their oscillations tend to zero there. Do not assume a global bound on the reciprocal profile.

## Sources

Derived here, with the [whole-line conventions](weak-eigenvectors-and-spectral-moments-on-the-line.md).
