---
declaration: theorem
---

# The homotopy category of a quasi-category is its edge category

For a quasi-category $C$, its path homotopy category
$hC=h(\operatorname{trunc}_2 C)$ is canonically isomorphic to
$h_2(\operatorname{trunc}_2 C)$. The isomorphism carries each vertex to its
vertex wrapper and each edge generator $j(e)$ to its parallel-edge homotopy
class $[e]$.

## Proof sketch

Put $V=\operatorname{trunc}_2 C$, with its two-truncated completion
properties. The path-category functor constructor defines $F:hV\to h_2V$ by
$x\mapsto\widehat x$ and $j(e)\mapsto[e]$. The edge-category identity and triangle
formulas verify its requirements. The edge-category functor constructor defines
$G:h_2V\to hV$ by the reverse assignments, using the path-category identity and
triangle formulas. Both constructions evaluate as specified on vertices and
edges. The two functor extensionality results, with reflexive object equalities,
show $GF=1_{hV}$ and $FG=1_{h_2V}$. Thus $F$ and $G$ are strict inverse functors.

## Depends on

- [Quasi-categories and inner horn fillers](../../quasi-category.md)
- [The homotopy category of a simplicial set](homotopy-category.md)
- [Truncation of a simplicial set](edge-homotopy-categories/simplicial-set-truncation.md)
- [The edge homotopy category](edge-homotopy-categories/edge-homotopy-category.md)

## Proof depends on

- [Two-truncated completion data of a quasi-category](edge-homotopy-categories/quasi-category-has-two-truncated-completion-data.md)
- [Constructing a functor from the native path homotopy category](edge-homotopy-categories/path-homotopy-category-functor-constructor.md)
- [Constructing a functor from the edge homotopy category](edge-homotopy-categories/edge-homotopy-category-functor-constructor.md)
- [Functors from the native path homotopy category are determined on edges](edge-homotopy-categories/path-homotopy-category-functor-extensionality.md)
- [Functors from the edge homotopy category are determined on edges](edge-homotopy-categories/edge-homotopy-category-functor-extensionality.md)
- [A triangle gives composition in the edge homotopy category](edge-homotopy-categories/edge-homotopy-category-triangle-composition.md)
- [A triangle gives composition in the path homotopy category](edge-homotopy-categories/path-homotopy-category-triangle-composition.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [fixed source](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Triangle presentation after Remark 1.2.3.4 and Proposition 1.2.3.9 with its full proof, pp 29–33.
