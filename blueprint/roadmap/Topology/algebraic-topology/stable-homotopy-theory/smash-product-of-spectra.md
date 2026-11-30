# The smash product of spectra

The stable category of spectra has a closed symmetric monoidal smash
product $E\wedge F$ with unit the sphere spectrum $\mathbb S$.
The smash product preserves colimits in each variable, and the suspension
spectrum construction is symmetric monoidal: for based CW complexes $X,Y$
there is a natural equivalence

$$
\Sigma^\infty X\wedge\Sigma^\infty Y \simeq \Sigma^\infty(X\wedge Y).
$$

On the right, the smash product is that of based spaces.

## Proof sketch

In symmetric spectra, take the left-derived smash product. The
pushout-product axiom for the stable model structure lets the point-set
product descend using cofibrant replacements. Its closed structure gives
the right adjoint to smashing with a fixed spectrum, and the free
suspension spectrum functor carries the based smash product to the
spectrum smash product.

## Depends on

- [Spectra](spectra.md)
- [Suspension spectra](suspension-spectra.md)
- [Sphere spectrum](../../not-yet-classified/stable-spectra-infinity-source/sphere-spectrum.md)
- [Smash of pointed objects](../../not-yet-classified/basic/smash.md)

## Proof depends on

- [Stable equivalences of symmetric spectra](../../not-yet-classified/stable-spectra-infinity-source/is-stable-equivalence.md)

## Sources

- M. Hovey, B. Shipley and J. Smith, “Symmetric spectra,” *Journal of the American Mathematical Society* **13** (2000), 149–208, §§2 and 5.
