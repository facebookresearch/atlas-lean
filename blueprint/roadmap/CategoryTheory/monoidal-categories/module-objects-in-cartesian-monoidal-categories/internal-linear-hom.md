# Internal objects of linear maps

In a cartesian closed category with finite limits, let $R$ be a commutative
ring object and $V,W$ internal $R$-modules. The internal object
$\operatorname{Lin}_R(V,W)\hookrightarrow W^V$ is the equalizer imposing
$f(v+v')=f(v)+f(v')$ and $f(rv)=rf(v)$ on generalized elements. Evaluation
is the restriction of $W^V\times V\to W$. Its additive and scalar operations
are pointwise, so evaluation is linear in the map argument and in the vector
argument separately. This is an internal object, not the external hom set.

The implemented equalizer presentation uses
`CategoryTheory.ModuleObjCat.linearHom` when its closed-object and equalizer
hypotheses apply; no alternative linear-map representation is prescribed.

## Depends on

- [Internal module objects](internal-module-object.md)
- [Monoidal closed category](../monoidal-closed-category.md)
- [Limit of a diagram: a cone with the universal property](../../limits-and-colimits/limits-of-diagrams/limit-of-diagram.md)

## Proof depends on


## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §1.3 and §7.1, linear-map spaces and bilinear evaluation. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
  These locators refer to the August 7, 2009 beta; print numbering remains to verify.
- A. Kock and G. E. Reyes, “Some calculus with extensive quantities: wave equation”,
  *Theory and Applications of Categories* 11(14) (2003), 321–336, §1, the internal linear-map equalizer defining extensive quantities.
  [Published article](https://users-math.au.dk/kock/korey7.pdf).
