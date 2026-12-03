# Fibrant complexes in the injective model

In the unbounded injective model, I is fibrant exactly when every I^n is injective and I
is K-injective, meaning Hom(C,I) is acyclic for every acyclic C.

## Proof sketch

Fibrancy lifts against acyclic monomorphisms. Disk inclusions induced by arbitrary
monomorphisms prove termwise injectivity. A map from an acyclic C extends through the
contractible cone of id_C, proving K-injectivity in all shifts. Conversely, extend a map
across an acyclic monomorphism degreewise using injectivity. Its differential defect is
a cocycle in Hom(B/A,I); K-injectivity writes it as a coboundary and corrects the graded
extension to a chain map.

## Depends on

- [The unbounded injective model structure](grothendieck-injective-model.md)

## Sources

- Beke, “Sheafifiable homotopy model categories, ” Mathematical Proceedings of the Cambridge Philosophical Society 129 (2000), 447–473 — [checked edition](https://doi.org/10.1017/S0305004100004722), Proposition 3.13 and model lifting axioms; explicit disk/cone/obstruction proof from this injective model.
- Mazza–Voevodsky–Weibel, Lecture Notes on Motivic Cohomology, Clay Mathematics Monographs 2 (2006) — [checked edition](https://www.claymath.org/library/monographs/cmim02c.pdf), Lecture 10, K-injective replacement context.
