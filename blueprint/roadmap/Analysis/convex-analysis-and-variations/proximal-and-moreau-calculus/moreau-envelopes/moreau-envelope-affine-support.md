# The envelope has an exact affine support at every point

For z∈H and a=(z-Pz)/λ, the Moreau envelope satisfies f_λ(w)≥f_λ(z)+⟨a,w-z⟩ for every w.

## Proof sketch

The proximal subgradient inequality gives f(y)≥f(Pz)+⟨a,y-Pz⟩. Minimize this affine lower bound plus ||y-w||²/(2λ) over y. Completing the square gives f(Pz)+⟨a,w-Pz⟩-λ||a||²/2, which equals f_λ(z)+⟨a,w-z⟩.

## Depends on

- [The Moreau envelope of a proper closed convex function](moreau-envelope.md)

## Proof depends on

- [The subgradient and Fenchel–Young characterization of the proximal minimum](../quadratic-minimization/quadratic-minimum-subgradient-characterization.md)

## Sources

- Jean-Jacques Moreau, Proximité et dualité dans un espace hilbertien, Bulletin de la Société Mathématique de France 93 (1965), 273–299 — [source edition](https://www.numdam.org/item/BSMF_1965__93__273_0/), §7.b exact affine minorants, equations(7.1)–(7.2), pp.284–285; scaled direct calculation.
