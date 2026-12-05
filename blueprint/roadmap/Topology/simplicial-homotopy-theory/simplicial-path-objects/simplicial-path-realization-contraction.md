# Realization of the simplicial path object contracts to degree zero

Let X be a simplicial presheaf of simplicial sets. In the infinity-category of presheaves of spaces, its path augmentation induces |P X|≃X_0. This is natural in X. The contraction is induced by the ordinal maps φ_a(0)=0 and φ_a(j+1)=j+1 if a(j)=1, and0 if a(j)=0, for monotone a:[n]→[1]. When X_0 is objectwise contractible, |P X| is contractible.

## Proof sketch

The explicit φ_a give a simplicial homotopy from jε to id_(PX), while εj=id_(X_0). These are also the extra-degeneracy contraction identities. Derived realization of the simplicial homotopy gives mutually inverse equivalences after objectwise realization; presheaf realizations are computed objectwise.

## Depends on

- [The initial-vertex simplicial path object](simplicial-path-object.md)
- [Geometric realization of a simplicial object](../../../CategoryTheory/higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/simplicial-geometric-realization.md)

## Proof depends on

- [Simplicial homotopy from an extra degeneracy](extra-degeneracy-simplicial-homotopy.md)
- [The extra-degeneracy section splits the augmentation](extra-degeneracy-section-augmentation.md)

## Sources

- Friedhelm Waldhausen, Algebraic K-theory of spaces, Lecture Notes in Mathematics 1126, Springer (1985), 318–419 — [source edition](https://doi.org/10.1007/BFb0074449), Lemma1.5.1 and its explicit φ_a proof, printedp341. The application here is to strict simplicial presheaves of simplicial sets.
