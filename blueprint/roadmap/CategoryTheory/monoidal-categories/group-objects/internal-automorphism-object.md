# Internal automorphism objects

In a cartesian closed category with finite limits, for an object $X$ let
$\operatorname{End}(X)=X^X$ have its internal identity and composition monoid.
Use diagrammatic composition: the first factor is applied first, so its
product on families is $(fg)(t,x)=g(t,f(t,x))$. Its internal unit object
$\operatorname{Aut}_{\rm int}(X)=\operatorname{End}(X)^\times$ is the group
of invertible parameterized endomorphisms. Evaluation is a right action
$x\triangleleft f=f(x)$ with $(x\triangleleft f)\triangleleft g=x\triangleleft(fg)$.
It is not the external set of global automorphisms.

## Depends on

- [Units of internal monoid objects](internal-units.md)
- [Monoidal closed category](../monoidal-closed-category.md)
- [End Mon](../closed-monoidal-categories-and-internal-homs/end-mon.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §5.1 (‘Groupoids’); §3.7 (‘Non-abelian theory of 1-forms’);
  the treatment of internal automorphism objects.
  [Publisher](https://doi.org/10.1017/CBO9780511691690).

- Related published source: Anders Kock, *Synthetic reasoning in differential geometry*,
  Revista Colombiana de Matemáticas 20 (1986), 129–146, §1, printed pp.129–137.
  [Published article](https://tildeweb.au.dk/au76680/SRDG.pdf).
  Related algebraic construction, interpreted internally in the source's topos.

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992,
  §V.6, internal group actions. [DOI](https://doi.org/10.1007/978-1-4612-0927-0).

- Related draft pointer: Kock, [August 7, 2009 beta](https://users-math.au.dk/kock/SGM-final.pdf),
  §5.1, Example 5.1.2 at M=1 and §3.7 evaluation convention. These are locators in that beta, not in the printed edition.
