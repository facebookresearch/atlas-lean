# An arithmetic Frobenius element raises roots of unity of order prime to p to the p-th power

Let $p$ be a prime, let $m \ge 1$ be an integer prime to $p$, and let $\sigma \in \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ be an
[arithmetic Frobenius element](../../../../../RingTheory/ramification/frobenius-elements/conjugacy-class-of-the-arithmetic-frobenius-at-a/arith-frob-conj-class.md) at $p$, for some place of $\overline{\mathbb{Q}}$ above $p$. Then
$\sigma(\zeta) = \zeta^p$ for every $m$-th root of unity $\zeta$.

Proof. The element $\sigma$ induces $x \mapsto x^p$ on the residue field of the place, so $\sigma(\zeta) \equiv \zeta^p$ modulo the
place. Both $\sigma(\zeta)$ and $\zeta^p$ are $m$-th roots of unity, and distinct $m$-th roots of unity stay distinct modulo the
place, since $\prod_{\eta^m = 1,\ \eta \ne 1} (1 - \eta) = m$ is prime to $p$. So $\sigma(\zeta) = \zeta^p$. In particular the
inertia groups at $p$, whose elements induce the identity on the residue field, fix the $m$-th roots of unity, as
[the cyclotomic field $\mathbb{Q}(\zeta_m)$ is unramified at $p$](../../../cyclotomic-fields/ramification-and-inertia-in-cyclotomic-fields/is-unramified-in-of-not-dvd.md).

## Depends on

- [Frobenius conjugacy class](../../../../../RingTheory/ramification/frobenius-elements/conjugacy-class-of-the-arithmetic-frobenius-at-a/arith-frob-conj-class.md), for the arithmetic Frobenius elements

## Proof depends on

This node has no prerequisites.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §3.1 and footnote (1), pp. 512–513, for the arithmetic
  Frobenius element.
