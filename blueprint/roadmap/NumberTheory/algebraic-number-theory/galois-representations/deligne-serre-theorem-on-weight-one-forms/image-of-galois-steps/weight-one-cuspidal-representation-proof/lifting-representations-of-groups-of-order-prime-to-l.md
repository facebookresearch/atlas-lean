# Lifting a representation of a finite group of order prime to ℓ to characteristic 0

Let $H$ be a finite group, $\ell$ a prime not dividing $|H|$, $K$ a number field containing the $e$-th roots of unity for the
exponent $e$ of $H$, $\lambda$ a place of $K$ above $\ell$ with valuation ring $\mathcal{O}_\lambda \subset K$ and residue field $k_\lambda$, and
$r \colon H \to \mathrm{GL}_n(k_\lambda)$ a homomorphism. Then there is a homomorphism
$\tilde r \colon H \to \mathrm{GL}_n(\mathcal{O}_\lambda)$ whose reduction modulo $\lambda$ is $r$.

Deligne and Serre use this in §8.6, "par un argument standard", for the identity representation
$G_\ell \to \mathrm{GL}_2(\mathbb{F}_\ell)$ of the image of
[the representation modulo ℓ](../../representations-mod-l-of-a-weight-one-cuspidal-eigenform.md), with $H = G_\ell$ of order at
most $A < \ell$ and $K$ containing the $n$-th roots of unity for every $n \le A$. The hypothesis on the roots of unity
cannot be dropped: the character of order $3$ of $\mathbb{Z}/3\mathbb{Z}$ that sends a generator to $2 \in \mathbb{F}_7^\times$
does not lift to $\mathbb{Z}_{(7)}^\times$, which has no element of order $3$.

Proof. Let $\widehat{\mathcal{O}}_\lambda$ be the completion of $\mathcal{O}_\lambda$, with the same residue field $k_\lambda$; as $\ell \nmid |H|$, the order
$|H|$ is a unit there. [The lifting over a complete ring](lifting-representations-of-groups-of-order-prime-to-l-proof/lifting-a-representation-over-a-complete-ring.md) gives
$\hat r \colon H \to \mathrm{GL}_n(\widehat{\mathcal{O}}_\lambda)$ reducing to $r$, and
[the descent of the characteristic polynomials](lifting-representations-of-groups-of-order-prime-to-l-proof/descent-of-the-characteristic-polynomials-to-the-valuation-ring.md) a
homomorphism $\sigma \colon H \to \mathrm{GL}_n(\mathcal{O}_\lambda)$ with the characteristic polynomials of $\hat r$, so that the reduction of $\sigma$
has those of $r$. By [the conjugation to a lift](lifting-representations-of-groups-of-order-prime-to-l-proof/conjugating-a-representation-to-a-lift.md) there is
$P \in \mathrm{GL}_n(\mathcal{O}_\lambda)$ such that $\tilde r = P \sigma P^{-1}$ reduces to $r$. The steps are in
[the folder of the proof](lifting-representations-of-groups-of-order-prime-to-l-proof/README.md).

## Depends on

This node has no prerequisites.

## Proof depends on

- [Lifting a representation of order prime to the residue characteristic over a complete ring](lifting-representations-of-groups-of-order-prime-to-l-proof/lifting-a-representation-over-a-complete-ring.md), for $\hat r$
- [Descent of the characteristic polynomials to the valuation ring](lifting-representations-of-groups-of-order-prime-to-l-proof/descent-of-the-characteristic-polynomials-to-the-valuation-ring.md), for $\sigma$
- [Conjugating a representation to a lift with the same characteristic polynomials](lifting-representations-of-groups-of-order-prime-to-l-proof/conjugating-a-representation-to-a-lift.md), for $P$

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §8.6, p. 526 ("L'ordre du groupe $G_l$ est premier à
  l. Il en résulte, par un argument standard, que la représentation identique $G_l \to \mathbf{GL}_2(\mathbf{F}_l)$ est la
  réduction mod $\lambda_l$ d'une représentation $G_l \to \mathbf{GL}_2(\mathfrak{O}_{\lambda_l})$, où $\mathfrak{O}_{\lambda_l}$ est l'anneau de
  la valuation $\lambda_l$").
