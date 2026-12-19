# Characterization of categories fibered in groupoids

A functor `$p \colon \mathcal{S} \to \mathcal{C}$` is a category fibered in groupoids if and only if it is a fibered category whose fiber categories `$\mathcal{S}_U$` are groupoids, equivalently if pullbacks exist along every base arrow and every morphism in `$\mathcal{S}$` is strongly cartesian.

Let `$\mathcal{C}$` be a category and let `$p \colon \mathcal{S} \to \mathcal{C}$` be a functor. The fiber category `$\mathcal{S}_U$` has objects given by pairs consisting of an object `$x$` of `$\mathcal{S}$` and an equality `$p(x)=U$`, and morphisms lying over the identity of `$U$`. Saying that this fiber category is a groupoid means that every morphism in its existing category structure is an isomorphism. Here pullbacks mean cartesian lifts along base arrows.

Recall that `$\mathcal{S}$` is **fibered in groupoids** over `$\mathcal{C}$` if:

1. for every morphism `$f \colon V \to U$` in `$\mathcal{C}$` and every `$x \in \operatorname{Ob}(\mathcal{S}_U)$`, there exists a morphism `$\phi \colon y \to x$` in `$\mathcal{S}$` with `$p(\phi) = f$`; and
2. for every pair of morphisms `$\phi \colon y \to x$` and `$\psi \colon z \to x$` in `$\mathcal{S}$` and every morphism `$h \colon p(y) \to p(z)$` in `$\mathcal{C}$` satisfying `$p(\psi) \circ h = p(\phi)$`, there exists a unique morphism `$\chi \colon y \to z$` in `$\mathcal{S}$` with `$p(\chi) = h$` and `$\psi \circ \chi = \phi$`.

In the first condition, `$p(\phi)=f$` includes equality of the mapped endpoints with `$V$` and `$U$` and equality of the arrows after those identifications. In Lean, `f ≫ g` means first `f`, then `g`, so the equations in the second condition are written `h ≫ p.map ψ = p.map φ` and `χ ≫ ψ = φ`.

**Lemma.** The following conditions on a functor `$p \colon \mathcal{S} \to \mathcal{C}$` are equivalent:

1. `$p \colon \mathcal{S} \to \mathcal{C}$` is a category fibered in groupoids;
2. `$p \colon \mathcal{S} \to \mathcal{C}$` is a fibered category and every morphism of `$\mathcal{S}$` is strongly cartesian;
3. `$p \colon \mathcal{S} \to \mathcal{C}$` is a fibered category and for every `$U \in \operatorname{Ob}(\mathcal{C})$` the fiber category `$\mathcal{S}_U$` is a groupoid.

## Expansion

Statement prerequisites:

- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)
- [Equivalence of categories](../../../CategoryTheory/categories-and-functors/isomorphisms-equivalences-and-transport/equivalence-of-categories.md)

Proof prerequisites:

- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)
- [Equivalence of categories](../../../CategoryTheory/categories-and-functors/isomorphisms-equivalences-and-transport/equivalence-of-categories.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Definition ([Tag 003T](https://stacks.math.columbia.edu/tag/003T)) and Lemma ([Tag 003V](https://stacks.math.columbia.edu/tag/003V)).
- A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in *Fundamental Algebraic Geometry*, Math. Surveys Monogr. 123, AMS, 2005, §3.3, Proposition 3.22, pp. 58–60.
