# Vector fields form a module over the functions

Let $\mathcal E$ be a cartesian closed category with finite limits, let $R$ be a
commutative ring object, and let $M$ be infinitesimally linear.
The exponential $R^M$ is a commutative ring object by pointwise operations.
The object $\operatorname{Vect}(M)$ is an $R^M$-module object, with

$$
(f\cdot X)(m,d)=X(m,f(m)d),\qquad 0(m,d)=m,
$$

and addition obtained by adding the two tangent vectors $X(m,-)$ and $Y(m,-)$
in $T_mM$ for each $m$.
Explicitly, if $\ell_m:D(2)\to M$ is their unique common extension, then
$(X+Y)(m,d)=\ell_m(d,d)$. Negation is $(-X)(m,d)=X(m,-d)$.
These formulas define morphisms of the internal objects, not just operations on
global vector fields; the module laws hold with arbitrary parameters.
Restriction of scalars along the constant-functions morphism $R\to R^M$ also
makes $\operatorname{Vect}(M)$ an $R$-module object.

## Depends on

- [Vector field](vector-field.md)
- [Infinitesimally linear object](../infinitesimally-linear-and-microlinear-objects/infinitesimally-linear-object.md)
- [Modules satisfying the vector form of the Kock–Lawvere axiom](../../kock-lawvere-axiom/modules-satisfying-the-kock-lawvere-axiom/kock-lawvere-axiom-for-modules.md)
- [Tangent spaces of an infinitesimally linear object are modules](../tangent-bundles/tangent-spaces-are-modules.md)

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, Proposition I.8.3
  and the pointwise operations preceding it.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
