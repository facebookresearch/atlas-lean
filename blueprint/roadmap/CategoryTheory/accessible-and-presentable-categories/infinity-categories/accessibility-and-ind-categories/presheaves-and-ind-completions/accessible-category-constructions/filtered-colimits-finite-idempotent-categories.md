# Filtered colimits of finitely cocomplete idempotent categories

Let K be U-small filtered and let K→Cat_V be a diagram of small idempotent-complete infinity-categories admitting finite colimits, with transition functors preserving finite colimits. Its Cat_V colimit is idempotent complete and finitely cocomplete; a functor from it preserves finite colimits if and only if all its restrictions do.

## Proof sketch

Replace the U-small filtered index by a cofinal filtered ordinary poset, then use the strict quasi-category diagram-model theorem to compute its Cat colimit as an ordinary filtered simplicial-set colimit. Every finite diagram and finite colimit cone occurs at one stage. Its cone category is the filtered colimit of the stage cone categories, so the stage initial objects stay initial and give the finite colimits and their preservation. Idempotent completeness follows from the filtered-colimit closure of idempotent-complete infinity-categories admitting finite colimits, with finite-colimit-preserving functors.

## Depends on

- [Kappa-filtered infinity-category](../../kappa-filtered-infinity-category.md)
- [Colimit in an infinity-category](../../../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)
- [Idempotent complete infinity-category](../../../../../higher-categories/infinity-category-theory/idempotent-completion/idempotent-complete-infinity-category.md)

## Proof depends on

- [A cofinal filtered-poset model](../../filtered-poset-cofinal-model.md)
- [Filtered diagrams of infinity-categories have strict quasi-category models](../../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/filtered-quasi-category-diagram-model.md)

## Sources

- Akhil Mathew, The Galois group of a stable homotopy theory, Advances in Mathematics 291 (2016), 403–541, DOI 10.1016/j.aim.2015.12.017 — [source edition](https://arxiv.org/pdf/1404.2156v2), Proof of Lemma 6.23, final paragraph: filtered colimit retains idempotent completion.
- Jacob Lurie, Higher Algebra, author manuscript of 18 September 2017 — [source edition](https://www.math.ias.edu/~lurie/papers/HA.pdf), Lemma 7.3.5.10 and complete proof, the finitely cocomplete idempotent category statement.
