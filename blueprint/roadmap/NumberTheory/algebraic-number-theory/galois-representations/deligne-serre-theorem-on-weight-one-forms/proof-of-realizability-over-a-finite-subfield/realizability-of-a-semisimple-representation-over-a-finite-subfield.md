# Realizability of a semisimple representation over a finite subfield

Let $\Phi$ be a group, $k'$ a finite field and $\varphi \colon \Phi \to \mathrm{GL}_n(k')$ a semisimple representation. Let
$k$ be a subfield of $k'$ containing the coefficients of the polynomials $\det(1 - \varphi(s) T)$ for all $s \in \Phi$.
Then $\varphi$ is realizable over $k$: there is a representation $\rho \colon \Phi \to \mathrm{GL}_n(k)$ such that $\varphi$ is
isomorphic to $\rho$ followed by the inclusion $\mathrm{GL}_n(k) \subseteq \mathrm{GL}_n(k')$, that is, conjugate to it by an
element of $\mathrm{GL}_n(k')$.

Proof. Let $\sigma$ be an automorphism of $k'$ over $k$. The representation $\sigma(\varphi) = \sigma \circ \varphi$ is
semisimple, since $\sigma$ carries the invariant subspaces of $\varphi$ to those of $\sigma(\varphi)$ and complements to
complements, and for every $s \in \Phi$
$\det(1 - \sigma(\varphi(s)) T) = \sigma(\det(1 - \varphi(s) T)) = \det(1 - \varphi(s) T)$, because $\sigma$ fixes the
coefficients, which lie in $k$. By the
[Brauer–Nesbitt theorem](semisimple-representations-with-equal-characteristic-polynomials-are-isomorphic.md), $\sigma(\varphi)$ is
isomorphic to $\varphi$. So $\varphi$ is isomorphic to all its conjugates under $\operatorname{Gal}(k'/k)$, and by the
[descent over finite fields](descent-of-galois-stable-representations-over-finite-fields.md) it is realizable over $k$.

This is Lemme 6.13 of Deligne–Serre.

## Depends on

This node has no prerequisites.

## Proof depends on

- [Semisimple representations with the same characteristic polynomials are isomorphic](semisimple-representations-with-equal-characteristic-polynomials-are-isomorphic.md), for $\sigma(\varphi) \cong \varphi$
- [Descent of a Galois-stable semisimple representation over a finite field](descent-of-galois-stable-representations-over-finite-fields.md), for the realization over $k$

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): Lemme 6.13 and its proof, p. 523 ("Soit
  φ : Φ → $\mathbf{GL}_n(k')$ une représentation semi-simple d'un groupe Φ sur un corps fini k′. Soit k un sous-corps de k′
  contenant les coefficients des polynômes det(1 − φ(s)T), s ∈ Φ. Alors φ est réalisable sur k").
