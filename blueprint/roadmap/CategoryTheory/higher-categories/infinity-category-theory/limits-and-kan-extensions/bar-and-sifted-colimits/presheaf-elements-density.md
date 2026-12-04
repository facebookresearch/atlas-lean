# The category of elements presents a presheaf

For a U-small infinity-category C and a presheaf F:C^op→Spaces_U, let $C/F=C×_{P(C)}P(C)_{/F}$. Its objects are pairs (c,u:y(c)→F). The projection to C followed by Yoneda has its canonical cocone to F, and this cocone is a colimit: $F≃colim_{(c,u)∈C/F}y(c)$. The index is U-small up to equivalence.

## Proof sketch

The identity of P(C) is the left Kan extension of Yoneda along itself, whose comma category at F is the displayed category. In the source proof, evaluation at x turns its colimit cocone into the total space of pairs (c,u,a:x→c). The fibre over a value v∈F(x) contracts to (x,v,id_x); the two source deformation retractions prove the required equivalence at every x. Presheaf colimits are pointwise.

## Depends on

- [Space-valued presheaves on a small infinity-category](../../yoneda-and-presheaves/infinity-presheaf-category.md)
- [The higher Yoneda embedding](../../yoneda-and-presheaves/infinity-yoneda-embedding.md)
- [Colimit in an infinity-category](../infinity-colimit.md)

## Proof depends on

- [Pointwise left Kan extension](../../../../adjunctions-and-kan-extensions/infinity-kan-extensions/pointwise-left-kan-extension.md)
- [Colimits in functor infinity-categories are pointwise](../pointwise-functor-colimits.md)
- [The higher Yoneda embedding is fully faithful](../../yoneda-and-presheaves/infinity-yoneda-fully-faithful.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Lemma 5.1.5.3, pp321–322, full identity-as-Kan-extension proof and its E/E₀ deformation retractions; Proposition 5.3.5.4 identifies C/F with the right fibration classified by F.
