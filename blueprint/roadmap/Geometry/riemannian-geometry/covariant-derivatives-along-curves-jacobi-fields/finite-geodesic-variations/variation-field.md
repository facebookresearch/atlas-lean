# The Jacobi equation of a geodesic variation

Let $M$ be a smooth finite-dimensional Riemannian manifold without boundary, with its Levi-Civita connection. Let $a<b$ and let $F(s,t)$ be a smooth variation defined on a neighbourhood of $(-\epsilon,\epsilon)\times[a,b]$, with $\epsilon>0$. For each $|s|<\epsilon$, assume that $t\mapsto F(s,t)$ is an affinely parametrised geodesic on $[a,b]$, that is, $D_t\partial_tF(s,t)=0$ for every $t\in[a,b]$. Put $\gamma(t)=F(0,t)$ and $J(t)=\partial_s F(0,t)$. Then, **on $[a,b]$**,

$$D_t^2J=R(\dot\gamma,J)\dot\gamma.$$

Here $R(U,V)=[\nabla_U,\nabla_V]-\nabla_{[U,V]}$ with the usual vector-field bracket. If also $F(s,a)=p$ and $\partial_t F(s,a)=v+sw$ for fixed $v,w\in T_pM$, then $J(a)=0$ and $D_tJ(a)=w$. Values of a field outside the interval are not part of either conclusion.

## Proof

Write $T=\partial_tF$, $S=\partial_sF$. In coordinates, $D_tS-D_sT$ is the difference of the mixed partials of $F$ plus $\Gamma(T,S)-\Gamma(S,T)$. The first difference vanishes by symmetry of second derivatives; the other vanishes by symmetry of the Levi-Civita coefficients. Consequently $D_tD_tS=D_tD_sT$. Commute $D_t$ past $D_s$ on the field $T$: the difference is $R(T,S)T$. The term $D_sD_tT$ is zero because $D_tT=0$ for **each** member of the family. Restrict to $s=0$. The identities hold in the interior and extend to both endpoints by smoothness. When the start is fixed, $S(s,a)=0$ and $D_sT(s,a)$ is ordinary differentiation in the single vector space $T_pM$. This gives the two initial values.

## Radial case

In the radial case of Robbin and Salamon, $a=0$, $b=1$, $\|v\|<\operatorname{inj}(p)$, and $F(s,t)=\exp_p(t(v+sw))$. The strict inequality keeps $v+sw$ in that normal ball for small $s$, for **arbitrary** $w$. By construction the shots start at $p$ with velocities $v+sw$. Thus the displayed equation and both initial values apply even if $M$ is incomplete. This deduction does not construct the exponential map or realise a prescribed Jacobi field as a variation.

## Depends on

- [Covariant derivative along a curve at a time](../has-covariant-deriv-along.md)
- [The Riemann curvature endomorphism](../../curvature-of-riemannian-manifolds/riemann-curvature.md)

## Proof depends on

- [Smooth partitions of unity for localising the mixed-partial identity](../../../differential-topology/partition-of-unity-existence.md)
- [Commuting covariant derivatives of a field along a two-parameter map](curvature-commutator.md)
- [Christoffel symbols of the metric](../../levi-civita-connection/christoffel.md)
- [Symmetry of mixed partial derivatives](../../../../Analysis/real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)

## Sources

- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*, 12 January 2011 manuscript](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), §4.4.3, Lemma 4.54 and (4.46), printed p. 201 (PDF p. 209). The lemma uses the radial family; the calculation before imposing its initial values applies to a given smooth family of geodesics. See also Remark 2.72, (2.57), printed p. 129, for the torsion-free interchange.
- [Tau Ceti Riemannian geometry roadmap, §2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/RiemannianGeometry/README.md#L1495-L1526), forward variation and fixed-base radial case.
