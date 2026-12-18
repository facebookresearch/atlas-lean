# Full and faithful functors: F is full (faithful) if each map Hom(c, c') → Hom(Fc, Fc') it induces is surjective (injective)

Let $F \colon \mathsf{C} \to \mathsf{D}$ be a functor between categories. For objects $c, c'$ of $\mathsf{C}$, write $\mathsf{C}(c,c')$ for the collection of morphisms $c \to c'$ of $\mathsf{C}$, and similarly in $\mathsf{D}$. For each pair of objects $c, c'$ of $\mathsf{C}$, $F$ induces a function $\mathsf{C}(c,c') \to \mathsf{D}(Fc, Fc')$ that sends a morphism $f \colon c \to c'$ to $Ff$. The functor $F$ is *full* if each of these functions is surjective. It is *faithful* if each of them is injective.

## Depends on

- [Category](../category.md)
- [Functor](../functor.md)

## Sources

- Emily Riehl, Category Theory in Context, Aurora: Dover Modern Math Originals, Dover Publications, 2016.
