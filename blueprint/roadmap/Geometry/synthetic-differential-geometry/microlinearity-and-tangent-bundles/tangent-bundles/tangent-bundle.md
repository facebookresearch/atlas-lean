# Tangent bundle M^D

Let $\mathcal E$ be a cartesian closed category with finite limits, let $R$ be a
commutative ring object, put $D=\{d\in R\mid d^2=0\}$, and let $M$ be any object.
The **tangent bundle** of $M$ is

$$
TM=M^D,\qquad \pi_M:TM\to M,\qquad \pi_M(t)=t(0).
$$

For a point $x:1\to M$, the **tangent space** $T_xM$ is the pullback of $\pi_M$
along $x$. A tangent vector based at $x$ is a map $t:D\to M$ with $t(0)=x$.
For a generalized point $x:S\to M$, the same pullback is a family in
$\mathcal E/S$; its sections are maps $S\times D\to M$ restricting to $x$ at $0$.

A morphism $f:M\to N$ induces $Tf=f^D:TM\to TN$, given by $t\mapsto f\circ t$.
These morphisms preserve identities and composition, and satisfy
$\pi_N\circ Tf=f\circ\pi_M$. Thus $T=(-)^D$ is a functor and $\pi:T\Rightarrow
\operatorname{Id}_{\mathcal E}$ is natural.
The constant paths give a natural zero section $z_M:M\to TM$,
$z_M(m)(d)=m$.

## Depends on

- [The object D of first-order infinitesimals](../../kock-lawvere-axiom/the-kock-lawvere-axiom/first-order-infinitesimals.md)
- [Monoidal closed category](../../../../CategoryTheory/monoidal-categories/closed-monoidal-categories-and-internal-homs/monoidal-closed-category.md)
- [Categories with finite limits](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/finite-limits.md)

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, Definition I.7.1 and
  the tangent-bundle and functoriality paragraphs following it.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
