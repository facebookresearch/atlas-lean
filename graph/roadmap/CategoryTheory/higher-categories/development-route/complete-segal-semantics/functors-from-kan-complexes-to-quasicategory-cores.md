# Functors from a Kan complex into the core of a quasicategory

Let $A$ be a quasicategory and $K$ a Kan complex. The *core* of a quasicategory is its simplicial subset of the simplices all of whose edges are equivalences; it is a Kan complex. Write $\operatorname{Fun}(K,A)$ for the simplicial set whose $m$-simplices are the maps $K\times\Delta[m]\to A$; it is a quasicategory. As simplicial subsets of $\operatorname{Fun}(K,A)$,

$$
\operatorname{core}\bigl(\operatorname{Fun}(K,A)\bigr)=\operatorname{Fun}\bigl(K,\operatorname{core}(A)\bigr).
$$

So maps from $K$ into $\operatorname{core}(A)$ and natural transformations between them are exactly the functors $K\to A$ and the pointwise invertible natural transformations between them. The equality is false in general for a quasicategory $K$ that is not a Kan complex, for instance for $K=\Delta[1]$ when $A$ has a non-invertible edge.

## Depends on

- [Quasicategory](../../../../Topology/simplicial-homotopy-theory/quasi-category.md)
- [Kan complex](../../../../Topology/simplicial-homotopy-theory/kan-complex.md)
- [Quasicategory cores, equivalences and lifting](../../../../Topology/simplicial-homotopy-theory/development-route/quasicategory-core-equivalences.md)
- [Quasicategory core kan](../../../../Topology/simplicial-homotopy-theory/quasicategorical-models/quasicategory-core-kan.md)

## Proof depends on

- [Quasicategory cores, equivalences and lifting](../../../../Topology/simplicial-homotopy-theory/development-route/quasicategory-core-equivalences.md), for the pointwise criterion: an edge of a functor quasicategory is an equivalence if and only if its value at every object is one.

## Expansion

A good expansion compares the two simplicial subsets simplex by simplex, with the pointwise criterion for invertible natural transformations as its only input about functor quasicategories.

## Sources

- Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory*](https://emilyriehl.github.io/files/elements.pdf), Cambridge University Press, 2022, Definitions 12.1.8–12.1.10 and Lemma 12.1.12, pp. 361–362 (not read; unverified), for the core and the statement. The equality is derived here.
