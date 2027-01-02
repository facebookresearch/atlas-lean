# Maximum of a damped sine on the half-line

Let $m>0$ and $f(s)=e^{-s/m}\sin s$ for real $s$. Write $\alpha=\arctan m$, so that $0<\alpha<\pi/2$. On $s\ge0$ the function $|f|$ attains its maximum

$$|f(\alpha)|=f(\alpha)=\frac{m}{\sqrt{1+m^2}}\,e^{-\alpha/m}$$

at $s=\alpha$ and at no other point: $|f(s)|<f(\alpha)$ for every $s\ge0$ with $s\ne\alpha$.

## Depends on

- [The inverse tangent between its nearest poles](../../special-functions/elementary-transcendental-functions/principal-real-arctangent/the-inverse-tangent-between-its-nearest-poles.md): the principal arctangent $\alpha=\arctan m$.
- The real exponential and sine functions (plain text).

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md): for the interval $[0,T]$.
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): for $|f|$ on $[0,T]$.
- [Fermat's theorem at a local maximum](../../real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-rule.md): at a maximizer where $f>0$.
- [Fermat's theorem at a local minimum](../../real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-s-theorem-at-a-local-minimum.md): at a maximizer of $|f|$ where $f<0$.
- [Derivative of a product of functions with values in a normed algebra](../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): with $\mathbb K=\mathcal A=\mathbb R$, for $f'(s)=e^{-s/m}\bigl(\cos s-\tfrac1m\sin s\bigr)$.
- [Linear lower bound for the exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md): to choose $T$ with $e^{-T/m}<f(\alpha)$.
- [Periodicity of the complex tangent](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/periodicity-of-the-complex-tangent.md): at real arguments, $\tan(s+\pi)=\tan s$, so the solutions of $\tan s=m$ are $\alpha+k\pi$ with $k$ an integer.
- The derivatives of $s\mapsto e^{-s/m}$ and of $\sin$, the identity $\sin(s+\pi)=-\sin s$, and the values $\sin\alpha=m/\sqrt{1+m^2}$ and $\cos\alpha=1/\sqrt{1+m^2}$ (plain text).

## Expansion

- Formalize the maximum of $|e^{-s/m}\sin s|$ on $s\ge0$ and its unique maximizer.

## Sources

- The result is derived here.
