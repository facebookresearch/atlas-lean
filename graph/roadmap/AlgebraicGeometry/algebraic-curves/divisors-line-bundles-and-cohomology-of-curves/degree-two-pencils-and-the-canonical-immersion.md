# Degree two pencils and the canonical immersion

Let $C$ be a smooth proper connected curve of genus $g\ge 2$ over an algebraically closed field $F$. Let $\varphi_C:C\to\mathbb P^{g-1}_F$ be the canonical morphism defined by the complete system of regular differentials. For closed points $P,Q$ put

$$
h^0(P+Q)=\dim_F H^0(C,\mathcal O_C(P+Q)).
$$

Here $H^0(C,\mathcal O_C(P+Q))$ consists of zero and the nonzero rational functions with poles bounded by the divisor $P+Q$. The following are equivalent:

1. The canonical morphism $\varphi_C$ is a closed immersion.
2. For every pair $P,Q$, including $P=Q$, one has $h^0(P+Q)=1$. Equivalently, no pair has $h^0(P+Q)=2$.
3. The curve $C$ is not **hyperelliptic**: there is no finite morphism $C\to\mathbb P^1_F$ of degree two.

Degree means the degree of the function field extension, with no separability assumption.

## Depends on

- [Base point freeness of the canonical system](base-point-freeness-of-the-canonical-system.md), for the canonical morphism
- [Genus](coherent-curve-linear-series/genus.md)
- [Cohomology](coherent-curve-linear-series/cohomology.md)
- [Divisors on a curve](divisors-on-curves/divisors-on-a-curve/curve-divisor.md)
- [Projective Space](../../schemes-and-morphisms/projective-schemes-and-adic-thickenings/projective-space/projective-space.md)
- [Closed immersion of schemes](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/closed-and-open-immersions/closed-immersion-of-schemes.md)

## Proof depends on

- [Standard results of coherent cohomology on projective varieties](../../birational-geometry/standard-results-of-coherent-cohomology.md), for Serre duality, Riemann–Roch and the embedding criterion by separation of points and tangent vectors. The length-two test requires surjectivity of restriction to $P+Q$ for distinct points and to $2P$ for tangent vectors.
- [Smooth curves have discrete valuation rings as local rings](../../../RingTheory/algebras-and-differentials/localizations-of-smooth-and-tale-algebras/is-discrete-valuation-ring-localization.md)
- [Finite morphisms are the proper locally quasi-finite morphisms](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/zariski-s-main-theorem/finite-iff-proper-and-locally-quasi-finite.md)
- [A finite morphism of curves has constant degree](../javanpeykar-s-bound-for-belyi-curves/belyi-s-theorem-proof/finite-morphism-of-curves-constant-degree.md)
- [The rank-one criterion for finite flat morphisms](../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphisms-and-their-rank/is-iso-iff-finrank-eq.md)

## Sources

The equivalences are derived here.

- Robin Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977, Chapter IV, Lemma 5.1 and Proposition 5.2
  (not read; unverified).
