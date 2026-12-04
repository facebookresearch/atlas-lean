# Connections on microlinear objects

Let $\mathcal E$ be cartesian closed with finite limits, let $R$ be a
commutative ring object, and let $M$ be any object. Put $D=\{d\in R:d^2=0\}$
and $TM=M^D$, with bundle projection $\operatorname{ev}_0:TM\to M$.
An **affine connection** is a section
$H:TM\times_M TM\to M^{D\times D}$ of restriction to the two axes, satisfying

$$
H(u,v)(d,0)=u(d),\qquad H(u,v)(0,e)=v(e),
$$

$$
H(au,v)(d,e)=H(u,v)(ad,e),\qquad
H(u,av)(d,e)=H(u,v)(d,ae).
$$

Here $(at)(d)=t(ad)$. Symmetry means
$H(u,v)(d,e)=H(v,u)(e,d)$. The definition makes sense without a manifold or
finite-dimensionality assumption. If $R$ satisfies the general Weil KL axiom
and $M$ is microlinear, the homogeneity laws imply linearity for the two
canonical tangent-bundle structures. It is a horizontal splitting with both
linearity laws, not an arbitrary section.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [The second tangent bundle](../../microlinearity-and-tangent-bundles/iterated-tangent-bundles/second-tangent-bundle.md) — `af_89c944a7c539ae605b9679e8`
- [Microlinear object](../../microlinearity-and-tangent-bundles/infinitesimally-linear-and-microlinear-objects/microlinear-object.md) — `af_331fe7162e544be2efa3a094`
- [Tangent spaces of an infinitesimally linear object are modules](../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-spaces-are-modules.md) — `af_9bc6010725f2d612240a6635`
- [The general Kock–Lawvere axiom](../../kock-lawvere-axiom/spectra-of-weil-algebras/general-kock-lawvere-axiom.md) — `af_b70fc8ab45a9624bb3a2cc78`

## Proof depends on

None.

## Sources

- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*, Springer, 1991, §V.2,
  Definition 2.1; §V.1, Propositions 1.3–1.5. [DOI](https://doi.org/10.1007/978-1-4757-4143-8).
- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333, Cambridge
  University Press, 2006, §I.7 and Appendix D (microlinearity). [Author's
  copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
