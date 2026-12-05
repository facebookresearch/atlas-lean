# The object D of first-order infinitesimals

Let $\mathcal E$ be a cartesian category with finite limits, and let $R$ be a commutative ring
object. The **object of first-order infinitesimals** is the equalizer

$$
\iota:D\longrightarrow R
\quad\text{of}\quad
R\xrightarrow{x\mapsto x^2}R
\quad\text{and}\quad R\xrightarrow{0}R.
$$

Equivalently, $D=\{d\in R\mid d^2=0\}$, where this notation denotes a subobject, not the set of
global points. A morphism $d:T\to R$ factors uniquely through $D$ exactly when $d^2=0$ in
$\operatorname{Hom}(T,R)$. The zero of $R$ factors through a canonical point $0_D:1\to D$.

No field, nontriviality, characteristic or cartesian-closure assumption is needed for this
construction.

## Depends on

- [Commutative ring object](../../../../CategoryTheory/monoidal-categories/cartesian-monoidal-categories-and-algebra-objects/commutative-ring-object.md)
- [Finite limits](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/finite-limits.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.1, the definition of $D$ before Axiom 1; §II.5 before
  Proposition 5.1 gives the ring-object interpretation.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
