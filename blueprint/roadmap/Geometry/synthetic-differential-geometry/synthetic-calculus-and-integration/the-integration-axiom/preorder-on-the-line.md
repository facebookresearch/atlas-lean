# A preorder on the line

Let $\mathcal E$ be a topos and let $R$ be a commutative ring object. A **preorder on $R$ compatible
with its ring structure**, in the sense used for synthetic integration, is a relation
$\leq\ \subseteq R\times R$ that is

- transitive and reflexive: $x\leq y\wedge y\leq z\Rightarrow x\leq z$, and $x\leq x$;
- compatible with the ring structure: $x\leq y\Rightarrow x+z\leq y+z$;
  $x\leq y\wedge0\leq t\Rightarrow x\cdot t\leq y\cdot t$; and $0\leq1$;

and such that nilpotent elements lie between $0$ and $0$: for every $k\geq1$ and $d\in D_k$,
$0\leq d$ and $d\leq0$. The relation is not assumed antisymmetric: antisymmetry would force every
nilpotent element to be $0$.

## Depends on

- [Commutative ring object in a cartesian monoidal category](../../../../CategoryTheory/monoidal-categories/commutative-ring-object.md)
- [The objects D_k, D(n) and D_k(n)](../../kock-lawvere-axiom/higher-order-infinitesimals-and-taylor-formulae/higher-order-infinitesimals.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.13, (13.1) and (13.2), and the remark following them. [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
