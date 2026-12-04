# The Ambrose–Palais–Singer correspondence

Work in a ringed topos with $R$ a commutative $\mathbb Q$-algebra object.
Assume the generalized KL axiom for finite polynomial infinitesimal loci as
in Moerdijk–Reyes §V.1. In this formulation a **microlinear** object $M$
perceives every finite cocone of those loci which $R$ perceives as a colimit:
whenever $R^S\to\lim_i R^{S_i}$ is an isomorphism for such a cocone,
$M^S\to\lim_i M^{S_i}$ is also an isomorphism.

For such an $M$, there is a natural bijection between Joyal sprays and
symmetric affine connections
$H:TM\times_M TM\to M^{D\times D}$, characterized by

$$
s(t)(d_1+d_2)=H(t,t)(d_1,d_2)\qquad(d_1,d_2\in D).
$$

Here $TM=M^D$, and symmetry of $H$ includes simultaneous interchange of
its two tangent arguments and its two infinitesimal arguments. This is
Moerdijk–Reyes Theorem V.2.5; it requires no finite-free tangent-fibre
hypothesis and no local flow. Its perceived-colimit formulation is stated
explicitly rather than silently identifying different microlinearity conventions.

There is a **finite-dimensional partial-exponential refinement**. In the
external-Weil setting over a characteristic-zero field $k$, let $R$ satisfy
Axiom $1_k^W$, let $M$ be microlinear in Kock's finite Weil-diagram sense,
and assume every $T_xM$ is finite-free of rank $n$. Then Kock–Lavendhomme
Theorem 4.2 gives a third, naturally equivalent kind of data:

$$
e:D_2(TM)\to M,\qquad e_x(dt)=t(d)\quad(d\in D).
$$

Here $D_2(T_xM)$ is transported from $D_2(n)$ by any linear identification
$T_xM\cong R^n$; it is not an undefined infinitesimal subobject of an
arbitrary module. The correspondences satisfy

$$
H(t_1,t_2)(d_1,d_2)=e_x(d_1t_1+d_2t_2),\qquad
s(t)(\delta)=e_x(\delta t)\quad(\delta\in D_2).
$$

The ray factorization for this refinement follows from strong
microlinearity; it is not asserted to be literal surjectivity of the ray
map in the ambient topos. Neither part asserts a local or global flow.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [Sprays on a microlinear object](spray.md) — `af_66754d70b760e18ca519113e`
- [Connections on microlinear objects](../bundle-connections-and-curvature/connections-on-microlinear-objects.md) — `af_9a2812a6ce06f79923ed8cd6`
- [Microlinear object](../../microlinearity-and-tangent-bundles/infinitesimally-linear-and-microlinear-objects/microlinear-object.md) — `af_331fe7162e544be2efa3a094`
- [The general Kock–Lawvere axiom](../../kock-lawvere-axiom/spectra-of-weil-algebras/general-kock-lawvere-axiom.md) — `af_b70fc8ab45a9624bb3a2cc78`
- [Infinitesimal spaces of a finite-dimensional vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/infinitesimal-spaces-of-a-vector-space.md) — `af_ad89aaff952577cbb4fc0989`

## Proof depends on

None.

## Sources

- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*, Springer, 1991, §V.1,
  Definition 1.1 and the generalized KL axiom; §V.2, Theorem 2.5.
  [DOI](https://doi.org/10.1007/978-1-4757-4143-8).
- A. Kock and R. Lavendhomme, “Strong infinitesimal linearity, with applications to strong
  difference and affine connections”, *Cahiers de Topologie et Géométrie Différentielle
  Catégoriques* 25(3) (1984), 311–324, §1, Definition 1.3; §4, Proposition 4.1 and Theorem 4.2.
  [Published text](https://www.numdam.org/article/CTGDC_1984__25_3_311_0.pdf).
- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333, Cambridge
  University Press, 2006, Appendix D (the external Weil-diagram definition). [Author's
  copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
