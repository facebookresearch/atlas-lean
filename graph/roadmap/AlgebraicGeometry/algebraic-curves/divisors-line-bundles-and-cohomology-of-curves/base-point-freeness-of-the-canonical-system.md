# Base point freeness of the canonical system

Let $C$ be a smooth proper connected curve over an algebraically closed field $F$.
Write $g=\dim_F H^1(C,\mathcal O_C)$ for its genus and $\omega_C=\Omega^1_{C/F}$ for its line bundle of regular differentials. Suppose $g\ge 2$.

For every closed point $P$ of $C$,

$$
\dim_F H^0(C,\omega_C)=g,\qquad \dim_F H^0(C,\omega_C(-P))=g-1.
$$

Thus the canonical system has no base points: at each point some global differential does not vanish. Evaluation defines the **canonical morphism**

$$
\varphi_C:C\longrightarrow \mathbb P(H^0(C,\omega_C))\cong\mathbb P^{g-1}_F.
$$

Here $\mathbb P(V)$ parametrizes one-dimensional quotients of $V$. Choosing a basis gives projective coordinates, unique up to a linear change of coordinates.

## Depends on

- [Is Proper Curve](coherent-curve-linear-series/is-proper-curve.md)
- [Smooth morphisms of schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Genus](coherent-curve-linear-series/genus.md)
- [Cohomology](coherent-curve-linear-series/cohomology.md)
- [Is Line Bundle](coherent-curve-linear-series/is-line-bundle.md)
- [Sheaf of relative Kähler differential forms and its universal derivation](../../schemes-and-morphisms/sheaves-of-modules-on-schemes/differential-forms-on-schemes/d0.md)
- [Divisors on a curve](divisors-on-curves/divisors-on-a-curve/curve-divisor.md)
- [Projective Space](../../schemes-and-morphisms/projective-schemes-and-adic-thickenings/projective-space/projective-space.md)

## Proof depends on

- [The sheaf of relative differentials of a smooth morphism to an affine scheme is locally free](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-vector-bundle-kaehler.md)
- [Global sections of a proper, geometrically reduced and geometrically connected scheme over a field](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/proper-schemes-over-a-field/constant-global-sections-over-a-field.md)
- [Smooth curves have discrete valuation rings as local rings](../../../RingTheory/algebras-and-differentials/localizations-of-smooth-and-tale-algebras/is-discrete-valuation-ring-localization.md)
- [Finite morphisms are the proper locally quasi-finite morphisms](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/zariski-s-main-theorem/finite-iff-proper-and-locally-quasi-finite.md)
- [A finite morphism of curves has constant degree](../javanpeykar-s-bound-for-belyi-curves/belyi-s-theorem-proof/finite-morphism-of-curves-constant-degree.md)
- [The rank-one criterion for finite flat morphisms](../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphisms-and-their-rank/is-iso-iff-finrank-eq.md)
- [Standard results of coherent cohomology on projective varieties](../../birational-geometry/standard-results-of-coherent-cohomology.md), for Serre duality and Riemann–Roch on a curve

## Sources

The dimension calculation and base point freeness are derived here.

- Robin Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977, Chapter IV, Lemma 5.1 and Proposition 5.2
  (not read; unverified).
