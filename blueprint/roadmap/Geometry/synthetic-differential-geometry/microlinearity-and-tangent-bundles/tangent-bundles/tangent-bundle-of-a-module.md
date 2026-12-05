# Tangent bundle of a module satisfying the vector form

Let $\mathcal E$ be a cartesian closed category with finite limits, let $R$ be a
commutative ring object, and let $V$ be an $R$-module object that is
**infinitesimally linear** and satisfies the vector form of the Kock–Lawvere axiom:

$$
\alpha:V\times V\xrightarrow{\ \cong\ }V^D,
\qquad \alpha(a,b)(d)=a+d b.
$$

The map $\alpha$ is an isomorphism of $R$-module bundles over $V$, where
$V\times V\to V$ is first projection, with the second factor carrying its usual
module structure, and $V^D\to V$ is evaluation at $0$, with the tangent module
structure.

For $t\in T_aV$, the unique $b\in V$ such that $t(d)=a+d b$ is its
**principal part**. The principal-part map $T_aV\to V$ is $R$-linear:
if $t_1,t_2$ have principal parts $b_1,b_2$, then $t_1+t_2$ has principal part
$b_1+b_2$, and $r\cdot t_1$ has principal part $r b_1$.
These assertions are internal and hold with arbitrary parameters.
Infinitesimal linearity of $V$ and its vector-form axiom are separate assumptions.

## Depends on

- [Tangent bundle M^D](tangent-bundle.md)
- [Infinitesimally linear object](../infinitesimally-linear-and-microlinear-objects/infinitesimally-linear-object.md)
- [Modules satisfying the vector form of the Kock–Lawvere axiom](../../kock-lawvere-axiom/modules-satisfying-the-kock-lawvere-axiom/kock-lawvere-axiom-for-modules.md)
- [Tangent spaces of an infinitesimally linear object are modules](tangent-spaces-are-modules.md)

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, Proposition I.7.3,
  its preceding hypothesis paragraph, and the interpretation as a vector-bundle
  isomorphism following it, equation (7.4).
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
