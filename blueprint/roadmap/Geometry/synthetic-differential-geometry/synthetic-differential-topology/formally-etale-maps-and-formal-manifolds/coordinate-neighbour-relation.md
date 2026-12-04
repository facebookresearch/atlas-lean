# Coordinate neighbour relations

Let $\mathcal E$ have finite limits and let $R$ be a commutative ring object.
For external integers $r,n\geq0$, the **$r$th coordinate neighbour relation**
is the subobject

$$
C_{r,n}=\{(x,y)\in R^n\times R^n\mid x-y\in D_r(n)\}
\rightarrowtail R^n\times R^n,
$$

where $D_r(n)$ is the locus on which every product of $r+1$ coordinates,
with repetitions allowed, is zero. Write $x\sim_r y$ for membership in
$C_{r,n}$. This subobject is the pullback of $D_r(n)\rightarrowtail R^n$
along subtraction. It has the two coordinate projections to $R^n$.

The empty-coordinate convention is $R^0=D_r(0)=1$. Consequently the formula
also defines the dimension-zero relation; $D_0(n)$ is the zero singleton.
No invertibility of $2$, characteristic condition, or KL axiom enters the
definition.

## Depends on

- [The objects D_k, D(n) and D_k(n)](../../kock-lawvere-axiom/higher-order-infinitesimals-and-taylor-formulae/higher-order-infinitesimals.md)
- [Commutative ring object](../../../../CategoryTheory/monoidal-categories/commutative-ring-object.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.6, the coordinate neighbour relation
  before (6.7), and §I.17, the pullback relation in Lemma 17.2. The
  empty-coordinate convention extends these finite-product definitions.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
