# Termwise-injective resolutions of Nisnevich coefficient complexes

Let $k$ be a field and choose a small skeleton of the smooth separated finite-type $k$-schemes with the Nisnevich topology. Let $\mathcal C$ be its category of sheaves of abelian groups. There exist a functor
$I:\mathrm{Ch}(\mathcal C)\to\mathrm{Ch}(\mathcal C)$ on unbounded cochain complexes and a natural monomorphic quasi-isomorphism $\eta_C:C\hookrightarrow I(C)$ such that every $I(C)^n$ is injective and every $I(C)$ is K-injective.

Here K-injectivity means that the cochain complex $\operatorname{Hom}^{\bullet}(E,I(C))$ is acyclic for every acyclic cochain complex $E$. The conclusion holds in every integer degree, with no boundedness condition on $C$. It concerns an ordinary injective resolution; motivic locality is a further assertion about the coefficient complexes.

## Construction

The sheaf category is Grothendieck abelian. In its unbounded injective model, factor the map $C\to0$ functorially as a trivial cofibration followed by a fibration. The first map is a monomorphic quasi-isomorphism. The fibrant-complex characterization gives termwise injectivity and the stated acyclicity of all Hom complexes.

## Depends on

- [Termwise injectivity of a resolution functor](../../../not-yet-classified/motivic-realization-comparisons/is-termwise-injective.md)
- [Grothendieck abelian categories](../../../../CategoryTheory/homological-algebra/unbounded-injective-complexes/grothendieck-abelian-category.md)
- [Cochain complexes](../../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md)

## Proof depends on

- [Functorial unbounded injective replacement](../../../../CategoryTheory/homological-algebra/unbounded-injective-complexes/functorial-injective-fibrant-replacement.md)
- [Fibrant complexes in the injective model](../../../../CategoryTheory/homological-algebra/unbounded-injective-complexes/injective-model-fibrant-complex.md)

## Sources

- Beke, “Sheafifiable homotopy model categories,” Mathematical Proceedings of the Cambridge Philosophical Society 129 (2000), 447–473 — [published source](https://doi.org/10.1017/S0305004100004722), Theorem 1.7, Proposition 3.13 and Remark 3.15: the unbounded injective model and its functorial fibrant replacement.

## Expansion

Supply the Grothendieck sheaf-category construction and the full unbounded injective-model recognition and fibrant-complex characterization. A resolution only in bounded-below complexes does not establish the stated functor on all unbounded complexes. The monomorphic augmentation is furnished by the trivial-cofibration factorization; it is stronger than the quasi-isomorphism augmentation alone.
