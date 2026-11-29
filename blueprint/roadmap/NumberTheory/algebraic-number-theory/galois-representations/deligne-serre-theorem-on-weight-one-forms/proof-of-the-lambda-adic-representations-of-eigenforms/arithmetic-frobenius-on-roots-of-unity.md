# An arithmetic Frobenius element raises roots of unity of order prime to p to the p-th power

Let $K \subseteq L$ be fields, $A$ a valuation subring of $L$ with maximal ideal $\mathfrak{m}_A$, $q \ge 1$ an
integer, and $\sigma$ an automorphism of $L$ over $K$ that is a Frobenius element at $q$ for $A$: $\sigma(A) = A$,
and $\sigma$ induces $x \mapsto x^q$ on the residue field $A/\mathfrak{m}_A$. Let $m \ge 1$ be an integer that is a
unit of $A$. Then $\sigma(\zeta) = \zeta^q$ for every $\zeta \in L$ with $\zeta^m = 1$.

In particular, let $p$ be a prime, $m \ge 1$ an integer prime to $p$, and
$\sigma \in \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ an
[arithmetic Frobenius element](../../../../../RingTheory/ramification/frobenius-elements/conjugacy-class-of-the-arithmetic-frobenius-at-a/arith-frob-conj-class.md)
at $p$ for some place of $\overline{\mathbb{Q}}$ above $p$. With $A$ the valuation ring of that place and $q = p$,
$m$ is a unit of $A$, so $\sigma(\zeta) = \zeta^p$ for every $m$-th root of unity $\zeta$.

Proof. Roots of unity lie in $A$, and as $\sigma$ induces $x \mapsto x^q$ on $A/\mathfrak{m}_A$,
$\sigma(\zeta) - \zeta^q \in \mathfrak{m}_A$. Suppose $\sigma(\zeta) \ne \zeta^q$. Then
$\eta = \sigma(\zeta)\, \zeta^{-q} \ne 1$ satisfies $\eta^m = 1$, so $\sum_{i < m} \eta^i = 0$ and
$m = \sum_{i < m} (1 - \eta^i)$ is a multiple of $1 - \eta$ in $A$. As $m$ is a unit of $A$, so is $1 - \eta$, and
$\sigma(\zeta) - \zeta^q = -\zeta^q (1 - \eta)$ is a unit, not in $\mathfrak{m}_A$: a contradiction. In particular the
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
