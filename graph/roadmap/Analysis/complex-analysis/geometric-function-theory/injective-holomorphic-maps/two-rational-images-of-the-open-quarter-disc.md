# Two rational images of the open quarter-disc

Let $S=\{z\in\mathbb C:|z|<1,\ \operatorname{Re}z>0,\ \operatorname{Im}z>0\}$, and let $H=\{w\in\mathbb C:\operatorname{Re}w>0\}$. The maps

$$f(z)=\frac{1-z^4}{1+z^4},\qquad g(z)=i\left(\frac{1-z^2}{1+z^2}\right)^2$$

are biholomorphisms from $S$ onto $H\setminus(0,1]$ and $H$, respectively. The removed interval in the first image lies on the real axis; in particular $1$ is missing from the first image but not the second.

## Depends on

- [Open unit disc](../riemann-mapping-theorem/unit-disk.md): $S$ is the part of the disc strictly inside the first quadrant. Neither coordinate axis is included.
- [Biholomorphic maps between open sets of the plane](../riemann-mapping-theorem/is-biholomorphic-on.md): each map must be bijective onto its specified image and have a holomorphic inverse there.

## Proof depends on

- [Multiplication in polar form](../../../special-functions/elementary-transcendental-functions/the-principal-logarithm-of-a-product/multiplication-in-polar-form.md): for $z=r e^{i\theta}$ in $S$ one has $0<r<1$ and $0<\theta<\pi/2$. Taking the fourth power sends this angle interval bijectively to $(0,2\pi)$ and sends $r$ to $r^4$. Thus $z^4$ covers the unit disc minus the radial segment $I=\{t\in\mathbb R:0\le t<1\}$ exactly once. Squaring instead covers the open upper half-disc exactly once.
- [A Möbius map from the unit disk onto the upper half-plane](../bij-on-cayley-ball-upper-half-plane.md): put $T(v)=(1-v)/(1+v)$. The linked map is $iT$, so $T$ bijects the disc with $H$. It maps $I$ bijectively to $(0,1]$. Hence $f=T(z^4)$ has image $H\setminus(0,1]$ and is injective. For the other composition, $\operatorname{Im}T(v)=-2\operatorname{Im}v/|1+v|^2$, so $T$ maps the upper half-disc onto the fourth quadrant. Squaring maps that quadrant bijectively onto the lower half-plane by doubling angles in $(-\pi/2,0)$. Multiplication by $i$ then maps the lower half-plane onto $H$.
- [An injective holomorphic map is biholomorphic onto its image](is-biholomorphic-on-image-of-inj-on.md): the denominators are nonzero on $S$ since $|z|<1$. Both rational maps are holomorphic, and all the constituent changes of variable are injective on the regions just identified. Their inverses are therefore holomorphic on the asserted images.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=37), v1.10 (November 5, 2026), §2.2. The image computations and biholomorphy are posed as an exercise in Exercise 2.2.19, printed p. 37. The hint suggests composing maps; the intermediate domains and slit endpoints above verify the exercise.
