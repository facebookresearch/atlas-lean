# Sprays on a microlinear object

Let $\mathcal E$ be cartesian closed with finite limits, let $R$ be a
commutative ring object, and let $M$ be any object. Put
$D=\{d:d^2=0\}$, $D_2=\{\delta:\delta^3=0\}$ and $TM=M^D$.
For $t\in TM$ define $(at)(d)=t(ad)$.

A **Joyal spray** is a morphism $s:TM\to M^{D_2}$ satisfying

$$
s(t)|_D=t,\qquad s(at)(\delta)=s(t)(a\delta)
\quad(a\in R,\ \delta\in D_2).
$$

A **Lawvere spray** is a morphism $S:TM\to M^{D\times D}$ with

$$
S(t)(d,0)=t(d),\qquad S(t)(0,e)=t(e),\qquad
S(at)(d,e)=S(t)(ad,ae).
$$

Every Joyal spray gives a Lawvere spray by $S(t)(d,e)=s(t)(d+e)$.
These defining formulas require neither KL nor finite-dimensionality.

For the converse, Bunge–Sawyer assume infinitesimal linearity and the
following properties: every square with equal axis restrictions is fixed by
the flip (the iterated tangent bundle property); every symmetric square
factors through $D\times D\xrightarrow{+}D_2$; and
$M^{D_2}\to M^{D\times D}$ induced by this addition is monic. The latter
two conditions provide existence and uniqueness of the factorization.
They cannot be omitted for an arbitrary object merely because $S$ is a
second-order vector field. No local-flow existence is part of either definition.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [The second tangent bundle](../../microlinearity-and-tangent-bundles/iterated-tangent-bundles/second-tangent-bundle.md) — `af_89c944a7c539ae605b9679e8`
- [Infinitesimally linear object](../../microlinearity-and-tangent-bundles/infinitesimally-linear-and-microlinear-objects/infinitesimally-linear-object.md) — `af_59fa91a72db3219d409346a0`
- [The symmetric functions property](../../microlinearity-and-tangent-bundles/iterated-tangent-bundles/symmetric-functions-property.md) — `af_765f1a56a5186260c8808868`

## Proof depends on

None.

## Sources

- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*, Springer, 1991, §V.2,
  Definition 2.4. [DOI](https://doi.org/10.1007/978-1-4757-4143-8).
- M. Bunge and P. Sawyer, “On connections, geodesics and sprays in synthetic differential geometry”,
  *Cahiers de Topologie et Géométrie Différentielle Catégoriques* 25(3) (1984), 221–258, §4, the two
  spray definitions and Proposition 1, pp.244–246. [Published
  text](https://www.numdam.org/article/CTGDC_1984__25_3_221_0.pdf).
- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333, Cambridge
  University Press, 2006, §I.4, Exercise 4.4 (symmetric functions); Appendix D. [Author's
  copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
