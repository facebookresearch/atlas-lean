# Local ring objects

Let $\mathcal E$ be a topos. A commutative ring object $R$ of $\mathcal E$ is **local** if, in the
internal logic of $\mathcal E$,

$$
\neg(0=1)\qquad\text{and}\qquad\forall x\in R\;\bigl((x\text{ invertible})\vee(1-x\text{ invertible})\bigr),
$$

where "$x$ invertible" means $\exists y\,(x\cdot y=1)$. Without the internal language: the global
elements $0,1:1\to R$ have empty intersection, and $\mathrm{Inv}(R)\cup(\mathrm{Inv}(R)+1)=R$ as
subobjects, where $\mathrm{Inv}(R)=\{x\mid\exists y\,(x\cdot y=1)\}$ and
$\mathrm{Inv}(R)+1=\{x\mid x-1\in\mathrm{Inv}(R)\}$. The axioms are geometric sentences, so the
theory of local rings is a geometric theory. Equivalently, if a sum $x+y$ is invertible then $x$ or
$y$ is invertible.

## Depends on

- [Commutative ring object in a cartesian monoidal category](../../../../CategoryTheory/monoidal-categories/commutative-ring-object.md)
- [Elementary topos](../../../../CategoryTheory/topos-theory/elementary-toposes/is-topos.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §II.9, the axioms (9.5)–(9.6) of local rings, (9.12)–(9.13) and the semantics-free
  description (9.14). [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §1.1, the formulation "if a sum is invertible, then at least one of the terms in it is
  invertible". [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
