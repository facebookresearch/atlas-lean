# Analytic capacity of a filled ellipse and its focal segment

Fix $c>0$ and $s\ge0$. Set $K_s=\{z\in\mathbb C:|z-c|+|z+c|\le 2c\cosh s\}$. For $s>0$ this is the filled ellipse with semiaxes $a=c\cosh s$ and $b=c\sinh s$; $K_0=[-c,c]$. Their analytic capacities are

$$
\gamma(K_s)=\frac{ce^s}{2}=\frac{a+b}{2},\qquad \gamma([-c,c])=\frac c2,
$$

where at $s=0$ take $a=c$, $b=0$. More precisely, put $R=e^s$ and $J_s(w)=\tfrac c2(Rw+(Rw)^{-1})$ on $|w|>1$. The extremal function normalized to have positive derivative at infinity is $f_s(z)=1/J_s^{-1}(z)$ on $\mathbb C\setminus K_s$. Every extremizer on this exterior is a constant of modulus one times $f_s$; no boundary values on $K_s$ are prescribed.

## Depends on

- [Analytic capacity](analytic-capacity.md): the admissible functions are bounded by one on the complement and vanish at infinity. Their derivative at infinity is $\lim_{|z|\to\infty}zf(z)$.

## Proof depends on

- [Open Bernstein ellipse](../../approximation-theory/chebyshev-series-and-interpolation/bernstein-ellipse.md): in Ivrii’s elliptic coordinates one has $z=\tfrac c2(v+v^{-1})$ for $v=e^{\sigma+i\tau}$. Indeed the real and imaginary parts are $c\cosh\sigma\cos\tau$ and $c\sinh\sigma\sin\tau$. For this $z$, $|z\pm c|=c|v\pm1|^2/(2|v|)$, so the sum of the focal distances is $c(|v|+|v|^{-1})$. Taking $v=Rw$ with $|w|>1$ maps into the exterior of $K_s$. Conversely, solve $v^2-(2z/c)v+1=0$ there. Its two roots have product one; neither can have modulus one, since such a root gives $z\in[-c,c]$. Exactly one root has modulus greater than one, and the distance identity and strict increase of $r+r^{-1}$ for $r>1$ give $|v|>R$. Thus the map is onto and one-to-one, even for $s=0$, where the boundary circle itself is not mapped injectively.
- [An injective holomorphic map is biholomorphic onto its image](../../complex-analysis/geometric-function-theory/injective-holomorphic-maps/is-biholomorphic-on-image-of-inj-on.md): $J_s$ has a holomorphic inverse on its exterior image. As $|z|\to\infty$, $|w|=|J_s^{-1}(z)|\to\infty$ by the formula for $J_s$ and $|w|>1$. Hence $f_s$ is admissible and $zf_s(z)=J_s(w)/w\to cR/2$.
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../../complex-analysis/cauchy-theory/isolated-singularities/riemann-removable-singularity.md): given an admissible $f$ with derivative $d$ at infinity, $g(\zeta)=f(J_s(1/\zeta))$ is holomorphic and bounded on $0<|\zeta|<1$. It extends by $g(0)=0$. Since $\zeta J_s(1/\zeta)\to cR/2$, the derivative at zero is $2d/(cR)$.
- [Schwarz lemma: a holomorphic map f of the unit disc into itself with f(0) = 0 satisfies |f(z)| ≤ |z| for every z in the disc](../../complex-analysis/geometric-function-theory/schwarz-pick-lemma/schwarz-lemma.md): apply the Schwarz lemma to $g$ (a nonconstant $g$ cannot attain modulus one in the disk). Thus $|g(\zeta)|\le|\zeta|$ and $|d|\le cR/2$. At equality, $g(\zeta)/\zeta$ extends at zero with modulus one there and is bounded by one everywhere. By the maximum modulus principle it is a unimodular constant, giving precisely the indicated extremizers.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=234), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.3.4, (6.3.10) and the description of the confocal level curves, printed p. 224. The exterior map is the complex form of those coordinates. The analytic-capacity computation, its extremizers and its application at the focal segment are deductions here, not statements attributed to Ivrii.
