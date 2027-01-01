# Derivative bounds for the flat function exp(−t^(−α))

Fix a real $\alpha>0$ and let $g:\mathbb R\to\mathbb R$ be given by $g(t)=\exp(-t^{-\alpha})$ for $t>0$ and $g(t)=0$ for $t\le0$, where $t^{-\alpha}$ is the [real power](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md). Let $0<\vartheta<1$ satisfy $\alpha\arcsin\vartheta<\pi/2$, and put $c=(1+\vartheta)^{-\alpha}\cos(\alpha\arcsin\vartheta)>0$. Then $g$ is infinitely differentiable on $(0,\infty)$, and for every $t>0$ and every $k\ge0$

$$
\bigl|g^{(k)}(t)\bigr|\le\frac{k!}{(\vartheta t)^k}\,\exp\bigl(-c\,t^{-\alpha}\bigr).
$$

## Depends on

- [Real power of a real number](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative $1/z$](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Cauchy estimates along a complex line](../../../../complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/norm-iterated-fderiv-apply-diag-le.md)

## Expansion

A good expansion extends $g$ to a holomorphic function on the right half-plane and estimates its modulus on the circle of radius $\vartheta t$ around $t$ separately from the Cauchy estimate.

## Sources

- The statement and its proof are derived here.
