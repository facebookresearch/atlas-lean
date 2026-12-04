# The second tangent bundle

Let $\mathcal E$ be a cartesian closed category with finite limits, $R$ a commutative ring object,
$D\subseteq R$ its first-order infinitesimals and $M$ an object. The **second tangent bundle** of $M$
is $T(TM)=(M^D)^D$, which the exponential law identifies with $M^{D\times D}$: an element is a map
$\tau:D\times D\to M$. Restriction along the two axes $D\to D\times D$, $d\mapsto(d,0)$ and
$d\mapsto(0,d)$, gives the two maps $T(TM)\to TM$, namely the bundle projection of $TM$ and the
tangent map $T(\pi_M)=\pi_M^D$. The twist $D\times D\to D\times D$, $(d_1,d_2)\mapsto(d_2,d_1)$,
induces a bijective map $T(TM)\to T(TM)$, the **flip**, which interchanges these two maps. If $M$ is
infinitesimally linear, then $TM\times_MTM\cong M^{D(2)}$, and restriction along the inclusion
$D(2)\subseteq D\times D$ gives a natural map $T(TM)\to TM\times_MTM$.

## Depends on

- [Tangent bundle M^D](../tangent-bundles/tangent-bundle.md)
- [Infinitesimally linear object](../infinitesimally-linear-and-microlinear-objects/infinitesimally-linear-object.md)
- [The objects D_k, D(n) and D_k(n)](../../kock-lawvere-axiom/higher-order-infinitesimals-and-taylor-formulae/higher-order-infinitesimals.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.7, Definition 7.1 and the functoriality of $T$, and Exercises 7.1 (the twist) and
  7.2, (7.5)–(7.6). [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
