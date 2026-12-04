# Local and infinitesimal exponential map properties

There are two different exponential-map properties.

**Infinitesimal factorization.** In the characteristic-zero external-Weil
setting, assume Axiom $1_k^W$, microlinearity of $M$ and finite-free tangent
fibres $T_xM\cong R^n$. For every Joyal spray $s$, there is a unique
partial exponential $e:D_2(TM)\to M$ with

$$
e_x(\delta t)=s(t)(\delta),\qquad e_x(dt)=t(d)
\quad(\delta\in D_2,\ d\in D).
$$

The perceived ray coequalizer of Kock–Lavendhomme Proposition 4.1 gives
this factorization. It does not assert an exponential on all of $TM$.

**Local flows.** In a ringed topos let $M$ be infinitesimally linear and
$S:TM\to T(TM)$ a Lawvere spray, with $TM=M^D$ and $p_M:TM\to M$.
The local exponential property additionally postulates a flow
$\phi:U\to TM$, where $U\hookrightarrow R\times TM$ is Penon open,
contains $D\times TM$, and contains $(1,0_M(x))$ for every $x\in M$.
Penon open means internally
$u\in U\Rightarrow(\forall v\in R\times TM,\ v\in U\lor\neg(v=u))$.
The flow has all three laws:

1. $\phi(d,t)=S(t)(d)$ for $d\in D$.
2. If $(a,t),(b,t),(a+b,t)\in U$, then $(a,\phi(b,t))\in U$ and
   $\phi(a+b,t)=\phi(a,\phi(b,t))$.
3. If $(ab,t),(a,bt)\in U$, then $\phi(a,bt)=b\phi(ab,t)$, where
   scalar multiplication on $TM$ is reparametrization of tangent vectors.

Put $D_S=\{t\in TM:(1,t)\in U\}$ and
$\exp_S(t)=p_M\phi(1,t)$. It is defined on this Penon-open neighbourhood
of the zero section, and

$$
\exp_S(at)=p_M\phi(a,t)
\quad\text{when }(a,t)\in U\text{ and }at\in D_S.
$$

In particular, $\exp_S(dt)=t(d)$ for $d\in D$ whenever $dt\in D_S$.
If the additional infinitesimal-neighbour principle
$d\in D\Rightarrow\neg\neg(d=0)$ is assumed, Penon openness puts every
such $dt$ in $D_S$; this is the principle used in the source's
short-vector-domain lemma. Neither arbitrary flow existence nor that
principle is silently deduced from microlinearity or scalar integration.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [Sprays on a microlinear object](spray.md) — `af_66754d70b760e18ca519113e`
- [Microlinear object](../../microlinearity-and-tangent-bundles/infinitesimally-linear-and-microlinear-objects/microlinear-object.md) — `af_331fe7162e544be2efa3a094`
- [Infinitesimally linear object](../../microlinearity-and-tangent-bundles/infinitesimally-linear-and-microlinear-objects/infinitesimally-linear-object.md) — `af_59fa91a72db3219d409346a0`
- [Connections on microlinear objects](../bundle-connections-and-curvature/connections-on-microlinear-objects.md) — `af_9a2812a6ce06f79923ed8cd6`
- [Infinitesimal spaces of a finite-dimensional vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/infinitesimal-spaces-of-a-vector-space.md) — `af_ad89aaff952577cbb4fc0989`

## Proof depends on

- [The Ambrose–Palais–Singer correspondence](ambrose-palais-singer.md) — `af_346a7b23f73738e0afae0b27`

## Sources

- A. Kock and R. Lavendhomme, “Strong infinitesimal linearity, with applications to strong
  difference and affine connections”, *Cahiers de Topologie et Géométrie Différentielle
  Catégoriques* 25(3) (1984), 311–324, §4, Proposition 4.1 and Theorem 4.2. [Published
  text](https://www.numdam.org/article/CTGDC_1984__25_3_311_0.pdf).
- M. Bunge and P. Sawyer, “On connections, geodesics and sprays in synthetic differential geometry”,
  *Cahiers de Topologie et Géométrie Différentielle Catégoriques* 25(3) (1984), 221–258, §4, the
  local-flow and local-exponential-property definitions, Proposition 3 and its corollary,
  pp.247–249. [Published text](https://www.numdam.org/article/CTGDC_1984__25_3_221_0.pdf).
- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333, Cambridge
  University Press, 2006, §III.10, Exercise 10.3 (logical/Penon opens). [Author's
  copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
