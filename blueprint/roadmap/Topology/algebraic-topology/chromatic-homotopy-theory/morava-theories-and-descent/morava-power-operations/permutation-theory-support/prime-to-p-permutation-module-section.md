# Prime-to-p permutation-module augmentations split

Fix a prime p and a commutative ring spectrum E whose coefficient ring is a Z_(p)-algebra. Let H be a finite group and A a finite H-set of size d prime to p. In Fun(BH,Mod_E), with E carrying the trivial H-action, the fold augmentation E[A]→E admits a section. Here E[A] is the free finite permutation E-module.

## Proof sketch

The permutation module is dualizable, with its dual identified with itself by the invariant basis pairing. Dualizing the fold gives a map tau:E→E[A]. After forgetting the H-action, the composite gamma=fold∘tau is multiplication by d on E, hence is an equivalence. Equivalences of H-action diagrams are detected on the underlying E-module, so gamma is an equivalence in Fun(BH,Mod_E). The map tau∘gamma^(−1) is the required section. This uses the actual equivariant inverse of gamma. The composite may retain higher H-action data, so its underlying degree does not identify it with a constant equivariant multiplication-by-d map.

## Depends on

- [Coherent group actions on E-modules](../permutation-action-models/coherent-e-module-group-action.md)
- [The finite permutation E-module and its fold](../permutation-action-models/finite-permutation-e-module.md)
- [Permutation duality and the dual fold](../permutation-action-models/permutation-duality-and-dual-fold.md)
- [Forgetting a coherent action detects equivalences](../permutation-action-models/e-module-action-forgetful-conservativity.md)
- [K-local completion of a Morava E-module](../e-modules-and-completion/morava-e-module-completion.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications11(2)(2009)327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proposition 3.10 and proof,p. 337 (arXiv v2 Proposition 3.18): the prime-to-p finite-orbit augmentation retraction.
