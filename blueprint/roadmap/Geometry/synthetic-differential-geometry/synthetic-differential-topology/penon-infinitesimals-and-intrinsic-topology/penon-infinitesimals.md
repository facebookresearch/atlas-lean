# Penon infinitesimals

Let $\mathcal E$ be an elementary topos. Negation and double negation below are
those of its internal intuitionistic logic.
For an object $X$ and a point $x:1\to X$, its **Penon infinitesimal neighbourhood**
is the double-negation closure of the singleton subobject:

$$
\Delta_X(x)=\{y\in X\mid\neg\neg(y=x)\}\hookrightarrow X.
$$

Uniformly in the base point, these neighbourhoods are the fibres of

$$
\Delta_X=\{(x,y)\in X\times X\mid\neg\neg(y=x)\}
\longrightarrow X,
$$

where the projection chooses the base point $x$. For a generalized point
$x:T\to X$, the corresponding family over $T$ is the pullback of $\Delta_X$
along $x\times X$, namely $\{(t,y)\in T\times X\mid\neg\neg(y=x(t))\}$.

For a commutative ring object $R$, write
$\Delta=\Delta_R(0)$ and
$\Delta(n)=\Delta_{R^n}(0)=\{v\in R^n\mid\neg\neg(v=0)\}$.
A ring structure or Kock–Lawvere axiom is unnecessary for the general
construction. Double negation is not replaced by equality or by a metric
smallness condition.

## Depends on

- [The double-negation topology](../../../../CategoryTheory/topos-theory/internal-logic/geometric-theories-and-topologies/double-negation-topology.md)
- [Elementary topos](../../../../CategoryTheory/topos-theory/elementary-toposes/is-topos.md)

## Proof depends on

None.

## Sources

- J. Penon, *Infinitésimaux et intuitionnisme*, Cahiers de topologie et géométrie
  différentielle catégoriques 22 (1981), no. 1, pp. 67–72: the formula
  $\neg\neg(x=0)$ on p. 68, and the definition of the neighbourhood of an
  arbitrary point and the diagonal object on pp. 69–70. These statements
  are unnumbered.
  [Published article](https://www.numdam.org/item/CTGDC_1981__22_1_67_0/).
- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §III.10, Exercise 10.2 and its
  germ-neighbourhood of the diagonal.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
