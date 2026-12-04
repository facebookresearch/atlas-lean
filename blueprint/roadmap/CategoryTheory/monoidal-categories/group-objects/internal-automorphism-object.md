# Internal automorphism objects

In a cartesian closed category with finite limits, for an object $X$ let
$\operatorname{End}(X)=X^X$ have its internal identity and composition monoid.
Use diagrammatic composition: the first factor is applied first, so its
product on families is $(fg)(t,x)=g(t,f(t,x))$. Its internal unit object
$\operatorname{Aut}_{\rm int}(X)=\operatorname{End}(X)^\times$ is the group
of invertible parameterized endomorphisms. Evaluation is a right action
$x\triangleleft f=f(x)$ with $(x\triangleleft f)\triangleleft g=x\triangleleft(fg)$.
It is not the external set of global automorphisms.

The endomorphism monoid is the construction `MonoidalClosed.endMon` in its
closed-object scope. For type-valued sheaves, `CategoryTheory.Sheaf.automorphismGroup`
is the corresponding implemented units construction with its stated closed-sheaf
hypotheses; this general definition is not restricted to that sheaf special case.

## Depends on

- [Units of internal monoid objects](internal-units.md)
- [Monoidal closed category](../monoidal-closed-category.md)

## Proof depends on


## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §5.1, Example 5.1.2 at M=1 and §3.7 evaluation convention. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
  These locators refer to the August 7, 2009 beta; print numbering remains to verify.
- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992,
  §V.6, internal group actions. [DOI](https://doi.org/10.1007/978-1-4612-0927-0).
