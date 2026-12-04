# Indexed functor

Let $\mathcal C,\mathcal D$ be $\mathcal S$-indexed categories. An **$\mathcal S$-indexed
functor** $T:\mathcal C\to\mathcal D$ is a functor
$T:\int\mathcal C\to\int\mathcal D$ over $\mathcal S$, meaning
$\pi_{\mathcal D}T=\pi_{\mathcal C}$, which preserves cartesian arrows. In the displayed
Grothendieck constructions this means that an arrow whose second component is invertible
has an image whose second component is invertible.

It therefore has fibre functors $T_A:\mathcal C_A\to\mathcal D_A$ and coherent canonical
reindexing isomorphisms

$$
T_A f^*_{\mathcal C}\cong f^*_{\mathcal D}T_B\qquad(f:A\to B).
$$

They are the isomorphisms obtained by sending the canonical cartesian lifts to cartesian
lifts; preservation merely of the base objects, without this cartesian-arrow condition,
is not the definition. No splitting, pullbacks or topos hypotheses are imposed.

## Depends on

- [Indexed category](indexed-category.md)
- [Grothendieck construction](grothendieck-construction.md)
- [Functor](../../categories-and-functors/functor.md)

## Proof depends on

## Sources

- B. Jacobs, *Categorical Logic and Type Theory*, North-Holland, 1999,
  §1.7, morphisms of fibrations over a fixed base and their fibre restrictions, and
  §§1.4 and 1.10, relating indexed categories to cloven fibrations.
  [Book](https://www.cs.ru.nl/B.Jacobs/CLT/bookinfo.html).
