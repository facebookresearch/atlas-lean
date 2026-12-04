# Connected envelopes from codiscreteness

Let $p:\mathcal E\to\mathcal S$ be a geometric morphism of elementary toposes with
$p_!\dashv p^*\dashv p_*\dashv p^!$, $p^*$ full and faithful, the Nullstellensatz and
Connected Codiscreteness. Then every object $Y\in\mathcal E$ admits a monomorphism
$Y\rightarrowtail Z$ with $p_!Z\cong1$.

A specific envelope is obtained by putting $X=Y+1$ and taking the pushout

$$
Z=X\amalg_{p^*p_*X}p^!p_*X
$$

of the counit $p^*p_*X\to X$ and the canonical
$\phi_{p_*X}:p^*p_*X\to p^!p_*X$; the map $Y\to X\to Z$ is monic.
The theorem supplies a **connected** envelope. It does not identify $Z$ itself as
contractible, and it does not assume finite-product preservation by $p_!$ or Continuity.

## Depends on

- [Connected, explicit and stable codiscreteness](connected-codiscreteness.md)
- [Equivalent Nullstellensatz conditions](../../../adjunctions-and-kan-extensions/points-to-pieces-transformations/nullstellensatz-conditions.md)
- [Fully faithful functor](../../../categories-and-functors/fully-faithful-functor.md)
- [Elementary topos](../../elementary-toposes/is-topos.md)

## Proof depends on

- [Unit and counit criteria for the canonical transformations](../../../adjunctions-and-kan-extensions/points-to-pieces-transformations/unit-and-counit-criteria.md)

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, Theory and Applications of Categories 30
  (2015), 909–932, Lemma 6.4 and its pushout construction.
  [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
