# Local Tate vanishing is equivalent to a split transfer

For a Bousfield localization L and finite G, local Tate vanishing on every G-object is
equivalent to vanishing on LS with trivial action, and equivalent to a section of
L(Σ∞_+BG→S).

## Proof sketch

Every local Tate object is a module over the local unit Tate ring. Its norm triangle
followed by basepoint evaluation identifies the transfer. A transfer section puts a
class of augmentation1 in the norm image; the basepoint unit lemma makes it a unit, so
the Tate ring is zero. Conversely, zero unit Tate makes the norm invertible and splits
the transfer.

## Depends on

- [Chromatic localization](../../../chromatic-localization.md)
- [The norm for a finite group action](../../../../stable-homotopy-theory/stable-structure/stable-limits-and-exactness/finite-group-norm-map.md)
- [The Tate spectrum of a finite group action](../../../../stable-homotopy-theory/stable-structure/stable-limits-and-exactness/tate-spectrum.md)

## Proof depends on

- [A cohomology class invertible at the basepoint is a unit](../chromatic-comparison-lemmas/chromatic-layers-and-coefficients/cohomology-unit-at-basepoint.md)

## Sources

- D. Clausen and A. Mathew, A short proof of telescopic Tate vanishing, Proceedings of the AMS 145 (2017), 5413–5417 — [checked edition](https://arxiv.org/abs/1608.02063v2), Proposition 2.3 and its commutative norm/evaluation triangle, pp. 2–3.
