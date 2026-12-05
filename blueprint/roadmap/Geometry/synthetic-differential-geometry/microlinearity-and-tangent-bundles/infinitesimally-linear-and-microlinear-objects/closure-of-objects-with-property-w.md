# Finite limits and exponentials of objects with Property W

Let $\mathcal E$ be a cartesian closed category with finite limits, and let $R$ be a
commutative ring object. Objects with Property W, in its parameterized form, are
closed under finite limits: if $M_1$ and $M_2$ have Property W, then so does
$M_1\times M_2$, and for morphisms $f,g:M_1\to M_2$ the equalizer
$\{m\in M_1\mid f(m)=g(m)\}$ has Property W. Moreover, if $M$ has Property W and $X$
is any object, then $M^X$ has Property W; in particular, so does $M^M$.

Only these closure properties are asserted. The equalizer statement uses Property W
for the codomain $M_2$ as well as for $M_1$; no claim is made for an arbitrary
subobject of an object with Property W.

## Proof sketch

Property W says that the morphism $M^D\to P_M$, $t\mapsto(t\circ\mu,t(0))$, is an
isomorphism, where $\mu:D\times D\to D$ is multiplication and $P_M$ is the pullback
of the axis restrictions $M^{D\times D}\to M^D\times M^D$ along the diagonal of
constant paths $M\to M^D\times M^D$. Thus $M$ perceives a particular finite cocone
as a colimit. The functors $(-)^D$, $(-)^{D\times D}$ and $(-)^X$ preserve limits,
limits commute with limits, and $(M^X)^Y\cong(M^Y)^X$ naturally.

## Depends on

- [Property W](property-w.md)
- [Categories with finite limits](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/finite-limits.md)
- [Monoidal closed category](../../../../CategoryTheory/monoidal-categories/closed-monoidal-categories-and-internal-homs/monoidal-closed-category.md)

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, §I.4, Exercise 4.3;
  §I.6, Exercise 6.6, for Property W; §I.9, its use for $M^M$ before (9.2).
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
