# Canonical embedding of a non-hyperelliptic curve

Let $C$ be a smooth proper connected curve of genus $g \ge 2$ over an algebraically closed field $F$, and let
$\omega_C = \Omega^1_{C/F}$ be its line bundle of regular differentials. The curve $C$ is **hyperelliptic** if there is a finite morphism
$C \to \mathbb{P}^1_F$ of degree $2$.

The line bundle $\omega_C$ has no base points: at each point some global section does not vanish. So it defines the **canonical morphism**
$C \to \mathbb{P}(H^0(C, \omega_C)) \cong \mathbb{P}^{g-1}_F$, unique up to a linear change of coordinates.

**Theorem.** The canonical morphism of $C$ is a closed immersion if and only if $C$ is not hyperelliptic.

## Depends on

- [Genus](coherent-curve-linear-series/genus.md)
- [Cohomology](coherent-curve-linear-series/cohomology.md)

## Proof depends on

- [Standard results of coherent cohomology on projective varieties](../../birational-geometry/standard-results-of-coherent-cohomology.md),
  for Serre duality, the Riemann–Roch formula and the criterion for a linear system to define a closed immersion

## Expansion

A good expansion starts by checking the statement against the source at the locator below, with its definition of a hyperelliptic curve and its
condition on the genus. It then has pages for

- the absence of base points of $\omega_C$ for $g \ge 2$;
- the criterion for $\omega_C$ to be very ample in terms of $\dim H^0(C, \mathcal{O}_C(P + Q))$ for points $P$, $Q$ of $C$;
- the equivalence between a pair of points with $\dim H^0(C, \mathcal{O}_C(P + Q)) = 2$ and a finite morphism $C \to \mathbb{P}^1_F$ of degree $2$.

## Sources

- Robin Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977, Chapter IV, Lemma 5.1 and Proposition 5.2
  (not read; unverified).
