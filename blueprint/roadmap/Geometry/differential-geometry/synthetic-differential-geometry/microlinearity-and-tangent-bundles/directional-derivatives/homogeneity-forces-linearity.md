# Homogeneity forces a map of modules to be linear

Let $\mathcal E$ be a cartesian closed category with finite limits, let $R$ be a
commutative ring object satisfying the Kock–Lawvere axiom, and let $U,V$ be internal
$R$-modules. Assume $V$ satisfies the vector form of the axiom.

If a morphism $f:U\to V$ satisfies

$$
f(r\cdot u)=r\cdot f(u)\qquad(r\in R,\ u\in U)
$$

internally, then $f$ is $R$-linear: it also satisfies
$f(u+v)=f(u)+f(v)$ and $f(0)=0$.
The condition and conclusion are uniform in arbitrary parameters. No infinitesimal
linearity or finite-dimensionality of $U$ or $V$ is assumed.

## Proof sketch

For fixed $x,y\in U$ and $d\in D$, apply the directional-derivative expansion to
$f(dx+dy)$, then expand the derivative at $dx$ around $0$. Since $d^2=0$, homogeneity
gives $d\cdot f(x+y)=d\cdot(f(x)+f(y))$. The vector axiom for $V$ cancels the
universally quantified $d$, proving additivity.

## Depends on

- [Modules satisfying the vector form of the Kock–Lawvere axiom](../../kock-lawvere-axiom/modules-satisfying-the-kock-lawvere-axiom/kock-lawvere-axiom-for-modules.md)
- [The Kock–Lawvere axiom](../../kock-lawvere-axiom/the-kock-lawvere-axiom/kock-lawvere-axiom.md)

## Proof depends on

- [Directional derivative along a vector field](directional-derivative.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, §I.10, Proposition 10.2
  and its proof, with the standing assumptions on $R$ and $V$ at the start of I.10.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
