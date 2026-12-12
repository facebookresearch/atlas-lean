# A punctured-disc coordinate outside two tangent closed discs

Remove from the complex plane the two closed discs of radius one centered at $i$ and $-i$. On the remaining domain

$$U=\{z\in\mathbb C:|z-i|>1,\ |z+i|>1\},$$

an explicit biholomorphism onto $\{u\in\mathbb C:0<|u|<1\}$, together with its inverse, is

$$F(z)=\frac{e^{\pi/z}-1}{e^{\pi/z}+1},\qquad F^{-1}(u)=\frac{\pi}{\operatorname{Log}((1+u)/(1-u))}.$$

Here $\operatorname{Log}$ is the principal logarithm. The source is a subset of the plane, not the sphere: the omitted target point $0$ would correspond to $z=\infty$.

## Depends on

- [Closed Disc](../../../not-yet-classified/amr22-problem7040/closed-disc.md): the tangency point $0$ belongs to both deleted discs.
- [Open unit disc](unit-disk.md) and [Biholomorphic maps between open sets of the plane](is-biholomorphic-on.md): the target omits only the center, and both the map and its inverse must be holomorphic.

## Proof depends on

- [Inverse of a Möbius transformation](../../mobius-transformations/inverse-of-a-mobius-transformation.md): inversion $w=1/z$ is its own inverse off zero. Writing $y=\operatorname{Im}z$, the two exterior inequalities are equivalent to $|z|^2>2|y|$. Since $\operatorname{Im}(1/z)=-y/|z|^2$, the image is exactly the strip $|\operatorname{Im}w|<1/2$ with $w=0$ removed.
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md): $v=e^{\pi w}$ maps the full strip bijectively onto the right half-plane, with inverse $w=\operatorname{Log}(v)/\pi$ because the principal argument there lies strictly between $-\pi/2$ and $\pi/2$. Removing $w=0$ removes exactly $v=1$.
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md): the preceding change of variable is holomorphic. Finally $u=(v-1)/(v+1)$ takes the right half-plane onto the open disc, since $|v-1|<|v+1|$ exactly when $\operatorname{Re}v>0$, and its inverse is $v=(1+u)/(1-u)$. It sends $1$ to $0$. Reversing the three steps gives the displayed inverse; its logarithm is evaluated in the right half-plane and is nonzero precisely because $u\ne0$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=37), v1.10 (November 5, 2026), §2.2. The construction is posed as an exercise in Exercise 2.2.18, printed p. 37. Lebl hints at inversion in the two circles; the strip calculation, the choice of exponential and the inverse above verify the exercise. For the strip-to-sector behavior of the exponential, see §1.2.4, p. 18.
