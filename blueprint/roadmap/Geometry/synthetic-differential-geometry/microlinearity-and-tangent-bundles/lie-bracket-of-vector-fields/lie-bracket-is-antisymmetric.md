# The Lie bracket is antisymmetric

Let $\mathcal E$ be a cartesian closed category with finite limits, let $R$ be a
commutative ring object, and let $M$ be infinitesimally linear and have Property W.
For any vector fields $X,Y$ on $M$, the bracket defined by the commutator convention
of I.9 satisfies

$$
[X,Y]=-[Y,X].
$$

Here negation is the module negation on vector fields,
$(-Z)(m,d)=Z(m,-d)$.
The equality holds internally, including arbitrary parameters.

## Proof sketch

The commutator for $X,Y$ is the inverse of the commutator for $Y,X$ with the two
infinitesimal parameters interchanged. Invertibility of infinitesimal transformations
and the uniqueness assertion in Property W identify the resulting vector fields.

## Depends on

- [Lie bracket of vector fields](lie-bracket-of-vector-fields.md)
- [Vector fields form a module over the functions](../vector-fields-and-infinitesimal-transformations/vector-fields-form-a-module.md)

## Proof depends on

- [Infinitesimal transformations are invertible](../vector-fields-and-infinitesimal-transformations/infinitesimal-transformations-are-invertible.md)
- [Property W](../infinitesimally-linear-and-microlinear-objects/property-w.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, Proposition I.9.1,
  with the negation convention of Exercise I.8.5.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
