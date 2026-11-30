# Conjugating a representation to a lift with the same characteristic polynomials

Let $H$ be a finite group, $\mathcal{O}$ a local ring with residue field $k$ in which $|H|$ is invertible, $\sigma \colon H \to \mathrm{GL}_n(\mathcal{O})$
and $r \colon H \to \mathrm{GL}_n(k)$ homomorphisms, and $\bar\sigma$ the reduction of $\sigma$. Suppose that
$\det(T - \bar\sigma(h)) = \det(T - r(h))$ for every $h \in H$. Then there is $P \in \mathrm{GL}_n(\mathcal{O})$ such that the reduction of
$P \sigma(h) P^{-1}$ is $r(h)$ for every $h \in H$.

Proof. As $|H|$ is invertible in $k$, the representations $\bar\sigma$ and $r$ are semisimple by Maschke's theorem. They have the same
characteristic polynomials, so by [the theorem of Brauer and Nesbitt](../../../proof-of-realizability-over-a-finite-subfield/semisimple-representations-with-equal-characteristic-polynomials-are-isomorphic.md) there is $Q \in \mathrm{GL}_n(k)$ with
$Q \bar\sigma(h) Q^{-1} = r(h)$ for every $h$. Any matrix $P$ over $\mathcal{O}$ reducing to $Q$ is invertible, as its determinant reduces to
a unit of $k$ and $\mathcal{O}$ is local.

## Depends on

This node has no prerequisites.

## Proof depends on

- [Semisimple representations with the same characteristic polynomials are isomorphic](../../../proof-of-realizability-over-a-finite-subfield/semisimple-representations-with-equal-characteristic-polynomials-are-isomorphic.md), the theorem of Brauer and Nesbitt, for $Q$

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §8.6, p. 526 ("par un argument standard").
