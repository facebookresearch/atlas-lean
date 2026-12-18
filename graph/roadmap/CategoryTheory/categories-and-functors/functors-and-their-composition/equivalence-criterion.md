# A functor is an equivalence iff it is fully faithful and essentially surjective

Let $F \colon \mathsf{C} \to \mathsf{D}$ be a functor between categories, and consider the following three properties of $F$:

- $F$ is full;
- $F$ is faithful;
- $F$ is essentially surjective on objects, meaning that every object $d$ of $\mathsf{D}$ is isomorphic to $Fc$ for some object $c$ of $\mathsf{C}$.

If $F$ is an equivalence of categories, then $F$ has all three properties. Conversely, assuming the axiom of choice, if $F$ has all three properties, then $F$ is an equivalence of categories.

## Proof sketch

Given $G$ and natural isomorphisms $\eta \colon 1 \cong GF$, $\epsilon \colon FG \cong 1$, the components $\epsilon_d$ give essential surjectivity. Naturality of $\eta$ gives $f = \eta_{c'}^{-1}\, GFf\, \eta_c$, so $F$, and likewise $G$, is faithful. For $g \colon Fc \to Fc'$, $f = \eta_{c'}^{-1}\, Gg\, \eta_c$ has $GFf = Gg$, hence $Ff = g$. Conversely, by the axiom of choice pick for each $d$ an object $Gd$ and an isomorphism $\epsilon_d \colon FGd \to d$. Full faithfulness defines $Gg$ as the unique preimage of $\epsilon_{d'}^{-1} g\, \epsilon_d$, and $\eta_c$ as the preimage of $\epsilon_{Fc}^{-1}$, an isomorphism inverted by the preimage of $\epsilon_{Fc}$. Functoriality and naturality follow from faithfulness.

## Expansion

A good expansion of this node links each result it uses: Axiom of choice.

## Depends on

- [Equivalence of categories](../equivalence-of-categories.md)
- [Essentially surjective functor: every object of the target category is isomorphic to the image of some object](essentially-surjective-functor.md)
- [Full and faithful functors: F is full (faithful) if each map Hom(c, c') → Hom(Fc, Fc') it induces is surjective (injective)](full-faithful-functor.md)
- [Functor](../functor.md)

## Proof depends on

- [Isomorphism in a category: a morphism f: c → d with a morphism g: d → c such that g f = 1_c and f g = 1_d](../../morphism-and-object-properties/isomorphism-in-category.md)
- [Natural isomorphism: a natural transformation between functors whose every component is an isomorphism](natural-isomorphism.md)
- [Natural transformation](../natural-transformation.md)

## Sources

- Emily Riehl, Category Theory in Context, Aurora: Dover Modern Math Originals, Dover Publications, 2016.
