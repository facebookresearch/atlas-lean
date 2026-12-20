# Two rational maps biholomorphic on the open quarter-disc

Let $S=\{z\in\mathbb C:|z|<1,\ \operatorname{Re}z>0,\ \operatorname{Im}z>0\}$. The maps

$$f(z)=\frac{1-z^4}{1+z^4},\qquad g(z)=i\left(\frac{1-z^2}{1+z^2}\right)^2$$

are holomorphic and injective on $S$, and each is a biholomorphism from $S$ onto its image $f(S)$, respectively $g(S)$.

## Depends on

- [Open unit disc](../riemann-mapping-theorem/unit-disk.md): $S$ is the part of the disc strictly inside the first quadrant. Neither coordinate axis is included.
- [Biholomorphic maps between open sets of the plane](../riemann-mapping-theorem/is-biholomorphic-on.md): each map must be bijective onto its image and have a holomorphic inverse there.

## Proof depends on

- [Multiplication in polar form](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/multiplication-in-polar-form.md), to see that the power maps in the two compositions are injective on the regions where they are applied.
- [A Möbius map from the unit disk onto the upper half-plane](../bij-on-cayley-ball-upper-half-plane.md): the linked map is $iT$ with $T(v)=(1-v)/(1+v)$, so $T$ is injective on the disc.
- [An injective holomorphic map is biholomorphic onto its image](is-biholomorphic-on-image-of-inj-on.md), applied to $f$ and $g$, whose denominators do not vanish on $S$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=37), v1.10 (November 5, 2026), §2.2, Exercise 2.2.19, printed p. 37: both maps are biholomorphisms onto their images, posed as an exercise whose hint suggests composing maps.
