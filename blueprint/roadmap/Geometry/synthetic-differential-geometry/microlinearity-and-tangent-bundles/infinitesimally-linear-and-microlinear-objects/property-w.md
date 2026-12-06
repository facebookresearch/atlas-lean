# Property W

Let $\mathcal E$ be a cartesian closed category with finite limits, let $R$ be a
commutative ring object, and put $D=\{d\in R\mid d^2=0\}$.
The multiplication morphism restricts to $\mu:D\times D\to D$,
$\mu(d_1,d_2)=d_1d_2$.

An object $M$ has **Property W** if every map $\tau:D\times D\to M$ such that

$$
\tau(d,0)=\tau(0,d)=\tau(0,0)\qquad(d\in D)
$$

has a unique factorization $\tau=t\circ\mu$ through a map $t:D\to M$.
This is required with arbitrary parameters: a map $S\times D\times D\to M$ with
these axis restrictions factors uniquely through
$\operatorname{id}_S\times\mu:S\times D\times D\to S\times D$.
Equivalently, precomposition with $\mu$ is an isomorphism from $M^D$ to the
subobject of $M^{D\times D}$ consisting of maps constant on both axes, with the
same constant value.

The condition concerns what maps into $M$ detect; it does not assert that every
$d\in D$ is a product of two elements of $D$.

## Depends on

- [The object D of first-order infinitesimals](../../kock-lawvere-axiom/the-kock-lawvere-axiom/first-order-infinitesimals.md)
- [Monoidal closed category](../../../../CategoryTheory/monoidal-categories/closed-monoidal-categories-and-internal-homs/monoidal-closed-category.md)
- [Categories with finite limits](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/finite-limits.md)

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, Exercise I.4.2 and
  the statement of Property W at the beginning of I.9.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
