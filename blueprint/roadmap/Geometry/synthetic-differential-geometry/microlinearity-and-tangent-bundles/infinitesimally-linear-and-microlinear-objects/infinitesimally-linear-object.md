# Infinitesimally linear object

Let $\mathcal E$ be a cartesian closed category with finite limits, let $R$ be a
commutative ring object, and put
$D=\{d\in R\mid d^2=0\}$ and
$D(n)=\{(d_1,\ldots,d_n)\in R^n\mid d_i d_j=0\text{ for all }i,j\}$.
Write $\iota_i:D\to D(n)$ for the inclusion in the $i$th coordinate.

An object $M$ is **infinitesimally linear** if, for every integer $n\geq2$, the
restriction morphism

$$
M^{D(n)}\longrightarrow
\underbrace{M^D\times_M\cdots\times_M M^D}_{n\text{ factors}}
$$

is an isomorphism; the maps to $M$ are evaluation at $0$.
Equivalently, every family $t_i:D\to M$ with a common value at $0$ has a unique
extension $\ell:D(n)\to M$ satisfying $\ell\circ\iota_i=t_i$.
This extension property is required with arbitrary parameters: at a stage $S$,
replace the displayed maps by $S\times D\to M$ and $S\times D(n)\to M$.

## Depends on

- [The objects D_k, D(n) and D_k(n)](../../kock-lawvere-axiom/higher-order-infinitesimals-and-taylor-formulae/higher-order-infinitesimals.md)
- [Monoidal closed category](../../../../CategoryTheory/monoidal-categories/closed-monoidal-categories-and-internal-homs/monoidal-closed-category.md)
- [Categories with finite limits](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/finite-limits.md)

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, Definition I.6.3 and
  Exercise I.6.5(i).
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
