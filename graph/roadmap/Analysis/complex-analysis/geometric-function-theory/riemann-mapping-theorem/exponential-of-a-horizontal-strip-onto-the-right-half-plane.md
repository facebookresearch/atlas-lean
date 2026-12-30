# The scaled exponential maps a horizontal strip bijectively onto the right half-plane

Let $a>0$, let $S_a=\{w\in\mathbb C:|\operatorname{Im}w|<a\}$ and let $H=\{v\in\mathbb C:\operatorname{Re}v>0\}$. Then $w\mapsto e^{\pi w/(2a)}$ is a bijection of $S_a$ onto $H$, with inverse $v\mapsto(2a/\pi)\operatorname{Log}v$, where $\operatorname{Log}$ is the principal logarithm. It sends $0$ to $1$, so it also maps $S_a\setminus\{0\}$ bijectively onto $H\setminus\{1\}$.

## Depends on

- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Principal logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-logarithm.md)

## Proof depends on

- [Complex exponential in real coordinates](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md): $\operatorname{Re}e^{x+iy}=e^x\cos y$, positive for $|y|<\pi/2$.
- The cosine is positive on $(-\pi/2,\pi/2)$ and nonpositive on $[\pi/2,\pi]$ and on $(-\pi,-\pi/2]$.
- [Equality of complex exponential values](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/equality-of-complex-exponential-values.md): injectivity: equal exponentials differ by $2\pi ik$, while two points of $\pi S_a/(2a)$ differ by less than $\pi$ in imaginary part.
- [A phase chosen in one turn](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-argument-of-a-complex-number/a-phase-chosen-in-one-turn.md): for $v\in H$, $v=|v|e^{i\theta}$ with $\theta=\operatorname{Arg}v$ and $\operatorname{Re}v=|v|\cos\theta>0$, so $|\operatorname{Arg}v|<\pi/2$.
- [Principal argument](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-argument.md)
- [Exponential of the principal logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/exponential-of-the-principal-logarithm.md): $e^{\operatorname{Log}v}=v$ gives surjectivity.
- [When the principal logarithm inverts the exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-logarithm-of-an-exponential.md): $\operatorname{Log}(e^z)=z$ when $|\operatorname{Im}z|<\pi/2$ identifies the inverse.

## Expansion

- Formalize the bijection, derived here.
- Link a page for the sign of the cosine on $(-\pi,\pi]$.

## Related topics

- [Normalized Riemann maps for a strip, a quadrant and a half-disc](normalized-riemann-maps-for-a-strip-a-quadrant-and-a-half-disc.md): the case $a=1$ appears in the normalized map of the strip $|\operatorname{Im}z|<1$.

## Sources

- Derived here.
