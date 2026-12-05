# Units of internal monoid objects

In a cartesian category with finite limits, for a monoid object $A$ define
its unit object by inverse pairs

$$
A^\times=\{(a,b)\in A\times A:ab=1=ba\}.
$$

Multiplication is $(a,b)(c,d)=(ac,db)$, unit $(1,1)$ and inverse $(a,b)^{-1}=(b,a)$.
Projection to $a$ is a monic monoid map: a two-sided inverse is unique.
These are internal equations and maps, valid at every parameter stage.

## Depends on

- [Group objects in a cartesian monoidal category](group-object.md)
- [Limit of a diagram: a cone with the universal property](../../limits-and-colimits/limits-of-diagrams/limit-of-diagram.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §5.1 (‘Groupoids’);
  the treatment of units of internal monoid objects.
  [Publisher](https://doi.org/10.1017/CBO9780511691690).

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992,
  §V.6, internal group objects and generalized-element laws. [DOI](https://doi.org/10.1007/978-1-4612-0927-0).

- Related draft pointer: Kock, [August 7, 2009 beta](https://users-math.au.dk/kock/SGM-final.pdf),
  §5.1, internal invertible arrows and automorphism objects. These are locators in that beta, not in the printed edition.
