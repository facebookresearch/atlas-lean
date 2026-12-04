# The Moreau envelope has a Lipschitz Fréchet gradient

The Moreau envelope is Fréchet differentiable everywhere, with gradient ∇f_λ(z)=(z-Pz)/λ. This gradient is1/λ-Lipschitz, hence continuous.

## Proof sketch

The affine-support lemma makes the first-order remainder nonnegative. Testing the minimum at Pz for the point z+h gives f_λ(z+h)-f_λ(z)-⟨a,h⟩≤||h||²/(2λ). Thus the remainder is o(||h||), proving the Fréchet derivative. Firm nonexpansiveness of P implies firm nonexpansiveness of I-P by expanding the squared norm, and therefore ||(I-P)z-(I-P)w||≤||z-w||. Dividing by λ gives the gradient bound.

## Depends on

- [The Moreau envelope of a proper closed convex function](moreau-envelope.md)
- [Riesz representation theorem for Hilbert spaces](../../../hilbert-spaces/riesz-representation-hilbert.md)

## Proof depends on

- [The envelope has an exact affine support at every point](moreau-envelope-affine-support.md)
- [The proximal map is firmly nonexpansive](../proximal-map-firm-nonexpansiveness.md)

## Sources

- Jean-Jacques Moreau, Proximité et dualité dans un espace hilbertien, Bulletin de la Société Mathématique de France 93 (1965), 273–299 — [source edition](https://www.numdam.org/item/BSMF_1965__93__273_0/), §7.d, full Fréchet remainder proof, p.286; positive-λ scaling.
