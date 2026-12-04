# Finite limits and exponentials of infinitesimally linear objects

Let $\mathcal E$ be a cartesian closed category with finite limits, and let $R$ be a
commutative ring object. The infinitesimally linear objects are closed under finite
limits in $\mathcal E$: if $M_1$ and $M_2$ are infinitesimally linear, then so is
$M_1\times M_2$, and for morphisms $f,g:M_1\to M_2$ the equalizer
$\{m\in M_1\mid f(m)=g(m)\}$ is infinitesimally linear. Moreover, if $M$ is
infinitesimally linear and $X$ is any object, then $M^X$ is infinitesimally linear.

These assertions concern infinitesimal linearity with arbitrary parameters.

## Proof sketch

Infinitesimal linearity says that the comparisons
$M^{D(n)}\to M^D\times_M\cdots\times_M M^D$ are invertible. The functors $(-)^{D(n)}$,
$(-)^D$ and $(-)^X$ preserve limits, limits commute with limits, and
$(M^X)^{D(n)}\cong(M^{D(n)})^X$ naturally.

## Depends on

- [Infinitesimally linear object](infinitesimally-linear-object.md)
- [Categories with finite limits](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/finite-limits.md)
- [Monoidal closed category](../../../../CategoryTheory/monoidal-categories/closed-monoidal-categories-and-internal-homs/monoidal-closed-category.md)

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, §I.6, Exercise 6.5,
  including its categorical reformulation and hints (i)–(iii).
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
