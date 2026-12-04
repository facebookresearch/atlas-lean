# The envelopes increase to the original closed convex function

For every z∈H, f_λ(z) increases to f(z), in the extended real sense, as λ decreases to0.

## Proof sketch

Decreasing λ increases every quadratic cost, hence the infimum; testing at z gives f_λ(z)≤f(z) when finite. If the increasing limit L were finite, an affine minorant ⟨b,x⟩+c and Young’s inequality give f_λ(z)≥⟨b,z⟩+c-λ||b||²+||Pz-z||²/(4λ). Therefore Pz→z. Lower semicontinuity gives f(z)≤liminf f(Pz)≤L. This proves equality at finite points, and excludes a finite L when f(z)=+infinity.

## Depends on

- [The Moreau envelope of a proper closed convex function](moreau-envelope.md)

## Proof depends on

- [A proper closed convex function has an affine minorant](../quadratic-minimization/proper-closed-convex-affine-minorant.md)

## Sources

- Jean-Jacques Moreau, Proximité et dualité dans un espace hilbertien, Bulletin de la Société Mathématique de France 93 (1965), 273–299 — [source edition](https://www.numdam.org/item/BSMF_1965__93__273_0/), §7.a–7.c, pp.284–286; explicit monotone-limit deduction from the read minimization and affine-minorant clauses.
