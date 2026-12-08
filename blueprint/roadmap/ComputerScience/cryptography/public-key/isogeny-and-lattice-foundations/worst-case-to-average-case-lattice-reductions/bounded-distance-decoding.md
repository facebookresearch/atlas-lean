# Bounded distance decoding

For `$\alpha<1/2$`, the _bounded distance decoding problem_ `$\mathrm{BDD}_{\alpha}$` is: given a basis of a lattice `$\Lambda$` and a target `$t\in\mathbb{R}^{n}$` with `$\mathrm{dist}(t,\Lambda)\le\alpha\,\lambda_1(\Lambda)$`, find the (unique) lattice vector closest to `$t$`. More generally one fixes an absolute distance bound `$d$` with `$d<\lambda_1(\Lambda)/2$` and decodes each target `$t$` with `$\mathrm{dist}(t,\Lambda)\le d$`. Uniqueness follows from the triangle inequality. The lattice is the full-rank lattice spanned by a basis of `$\mathbb{R}^n$` with `$0 < n$`; distance is the infimum distance to the lattice, closeness is by norm, and on either promise the closest lattice vector exists and is unique.

## Expansion

Statement prerequisites:

- [Approximate lattice problems GapSVP and SIVP](gapsvp-and-sivp.md)

## Sources

- Oded Regev, "On Lattices, Learning with Errors, Random Linear Codes, and Cryptography", JACM (2009); STOC (2005).
