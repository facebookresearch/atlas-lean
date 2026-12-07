# Vector field

Let $\mathcal E$ be a cartesian closed category with finite limits, let $R$ be a
commutative ring object, let $D=\{d\in R\mid d^2=0\}$, and let $M$ be an object.
A **vector field** on $M$ is a section
$\widehat X:M\to M^D$ of $\pi_M:M^D\to M$.

By exponential adjunction, this is equivalently a morphism

$$
X:M\times D\to M,\qquad X(m,0)=m,
$$

or a morphism $\check X:D\to M^M$ with $\check X(0)=\operatorname{id}_M$.
The map $\check X(d)$, given by $m\mapsto X(m,d)$, is the
**infinitesimal transformation** at $d$.
These equivalences are natural and include vector fields with arbitrary parameters.

The object $\operatorname{Vect}(M)$ of vector fields is the fibre over
$\operatorname{id}_M:1\to M^M$ of
$\pi_M^M:(M^D)^M\to M^M$.
It requires neither a particular model of $\mathcal E$ nor the assumption that $M$
is infinitesimally linear. Invertibility of its infinitesimal transformations is a
separate assertion.

## Depends on

- [Tangent bundle M^D](../tangent-bundles/tangent-bundle.md)
- [Monoidal closed category](../../../../CategoryTheory/monoidal-categories/closed-monoidal-categories-and-internal-homs/monoidal-closed-category.md)
- [Categories with finite limits](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/finite-limits.md)

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, I.8, equations
  (8.1)–(8.3) and the definition of infinitesimal transformations following them.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
