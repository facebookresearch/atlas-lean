# Number of torsion points on a symmetric theta divisor

Let $k$ be a number field and $A$ an
[abelian variety](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension
$g \ge 1$ over $k$ with a principal [polarization](../../rigidity-line-bundles-and-duality/polarization.md) $L$, which has a
[symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md) representative
over $k$; let $E$ be the effective divisor of $A$ associated with it. For an integer $N \ge 1$, let
$A[N]$ be the group of points of $A(\bar k)$ of order dividing $N$ and $t_N = \# (A[N] \cap E)$.
Then

$$t_N = O(N^{2g - 2}) \qquad (N \to \infty):$$

there is a real number $C$, depending on $A$ and $E$, with $t_N \le C N^{2g - 2}$ for every integer
$N \ge 1$.

Gaudron and Rémond use this bound in their proof of [Bost's bound by integrals of theta
functions](bost-bound-by-theta-integrals.md) (Théorème 8.1 of *Théorème des périodes et degrés
minimaux d'isogénies*), where the points of $A[N]$ on $E$ are those at which
[Lemme 8.3](neron-tate-height-and-normalized-theta-at-a-point.md) does not apply.

## Depends on

- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md), for principal polarizations
- [Is Symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md), for the
  symmetric representative of $L$
- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties over $k$

## Proof depends on

- [Raynaud's theorem on torsion points (Manin–Mumford)](torsion-points-on-a-theta-divisor-proof/manin-mumford.md),
  applied to the support of $E$ over $\bar k$
- [Points of order dividing N on a translate of a strict abelian subvariety](torsion-points-on-a-theta-divisor-proof/torsion-points-on-a-translate-of-a-strict-abelian-subvariety.md),
  for the bound on each translate

## Remarks

Gaudron and Rémond derive the bound from Raynaud's theorem
(the former Manin–Mumford conjecture), which they cite: the torsion points of $E$ lie in finitely
many translates of abelian subvarieties of $A$ other than $A$, and each such translate contains at
most $N^{2g - 2}$ points of $A[N]$.

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; arXiv:1105.1230 version 1, the
  version read, <https://arxiv.org/abs/1105.1230v1>: §8, the symmetric representative of $L$ and
  its divisor $E$, p. 35; the proof of Théorème 8.1, with $t_N = \operatorname{card}(A[N] \cap E)$,
  Raynaud's theorem and $t_N = O(N^{2g - 2})$, pp. 36–37.
- R. Pink and D. Roessler, *On Hrushovski's proof of the Manin-Mumford conjecture*, Proceedings of
  the International Congress of Mathematicians, Beijing 2002, vol. I, 539–546;
  [authors' version of 13 September 2002](https://people.math.ethz.ch/~pink/ftp/PR1.pdf),
  §1, Theorem 1.1, p. 1 (the finite cover by translates).
