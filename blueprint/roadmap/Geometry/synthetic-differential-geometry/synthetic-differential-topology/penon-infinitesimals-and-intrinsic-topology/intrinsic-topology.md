# The intrinsic (Penon) topology

Let $\mathcal E$ be an elementary topos and let $X$ be an object.
A subobject $U\hookrightarrow X$ is **Penon open**, or **intrinsically open**, if
its internal membership predicate satisfies

$$
\forall x\in U\ \forall y\in X:\quad
(y\in U)\ \lor\ \neg(y=x).
$$

The condition is interpreted in the internal logic, at every parameter object.
These are the open subobjects of the **intrinsic topology**, or **Penon topology**,
which Penon defined by purely logical means on every object of a topos.

The disjunctive condition is the definition. It is not replaced by stability of
$U$ under [Penon neighbourhoods](penon-infinitesimals.md), and neither a ring
object nor any model of synthetic differential geometry is involved.

## Depends on

- [Subobject lattices in a topos are Heyting algebras](../../../../CategoryTheory/topos-theory/internal-logic/generalized-elements-and-satisfaction/heyting-algebra-of-subobjects.md)
- [Elementary topos](../../../../CategoryTheory/topos-theory/elementary-toposes/is-topos.md)

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §III.10, Exercise 10.3 (Grayson–Penon),
  with its displayed definition of open subobject; Notes 2006, note 10, naming
  the resulting intrinsic Penon topology.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*,
  Springer, 1991, Appendix 5, on Penon's purely logical construction of a
  topology on all objects of a topos.
  [doi:10.1007/978-1-4757-4143-8](https://doi.org/10.1007/978-1-4757-4143-8).
