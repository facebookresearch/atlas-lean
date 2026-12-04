# Flatness kills the comma-category sphere obstruction

Let M be a fibrant flat E-module in the specified model, and let (F,f),(G,g) be cofibrant/fibrant finite-free objects over M. For every r≥0 and continuous map S^r→Map_(E/M)(F,G), there is a map (G,g)→(H,h) to another such finite-free object after which that sphere map extends over D^(r+1).

## Proof sketch

Choose a base slice map on the sphere; for r=0 use one of its two points. Its sphere/difference class lies in [Sigma^rF,K_g]. Project it to a:G′=Sigma^rF→G, with ga=0. Flat finite-relation factorization gives G→H0→M with the projected relation killed. Replace H0 over M and strictify the map G→H0, preserving those classes. The remaining slice class is therefore a boundary of some z:Sigma^(r+1)F→M in the stable mapping-fiber sequence. Add Sigma^(r+1)F as a summand to H0 and use z as its map to M. That boundary now vanishes because z lifts to this new module. A slice replacement and strictification give an actual finite-free target H over M. The final sphere class is zero, so the sphere extends over the disk. At r=0 the same calculation makes the two slice maps path-connected. This is the two-stage argument: kill the finite coefficient relation, then kill its chosen-nullhomotopy obstruction.

## Depends on

- [Flat Morava E-modules](../e-modules-and-completion/flat-morava-e-module.md)
- [Finite free Morava E-modules](../e-modules-and-completion/finite-free-morava-e-module.md)
- [Mapping fibers in the specified module slice](module-slice-mapping-fiber.md)
- [The topological model structure on EKMM R-modules](../../../../stable-homotopy-theory/ekmm-topological-module-model/ekmm-module-topological-model-structure.md)

## Proof depends on

- [Flat E-modules factor finite-free homotopy relations](flat-module-homotopy-relation-factorization.md)
- [Strictifying a finite-free map over the module](module-slice-map-strictification.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, HHA11(2)(2009)327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proposition3.7,p336 (arXivv2 Proposition3.14),the homotopy-filtered sphere condition stated immediately above it; exact two-stage expansion of that proof.
