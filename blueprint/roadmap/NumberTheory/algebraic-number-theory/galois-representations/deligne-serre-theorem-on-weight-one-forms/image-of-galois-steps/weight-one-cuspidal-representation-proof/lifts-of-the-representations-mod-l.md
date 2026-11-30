# Lifts of the representations modulo ℓ to characteristic 0

Keep the notation of [the Hecke polynomials modulo λ_ℓ](hecke-polynomials-modulo-lambda.md): $K$ contains the $n$-th roots of
unity for every $n \le A$, and $Y$ is the finite set of the polynomials $(1 - \alpha T)(1 - \beta T)$ with $\alpha, \beta \in K$ roots
of unity of order at most $A$. Let $L'$ be the set of $\ell \in L$ with $\ell > A$ such that distinct elements of $Y$ remain
distinct modulo $\lambda_\ell$, and let $\ell \in L'$, with $\mathcal{O}_{\lambda_\ell} \subset K$ the valuation ring of $\lambda_\ell$. Then there is a
representation

$$\rho \colon G \to \mathrm{GL}_2(\mathcal{O}_{\lambda_\ell}) \subset \mathrm{GL}_2(\mathbb{C}), \qquad G = \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}),$$

with the same kernel as $\rho_\ell$, hence finite image isomorphic to $G_\ell$, whose reduction modulo $\lambda_\ell$ is $\rho_\ell$,
unramified outside $N\ell$, and such that for every prime $p \nmid N\ell$

$$\det(1 - F_{\rho,p} T) \in Y \qquad \text{and} \qquad \det(1 - F_{\rho,p} T) \equiv 1 - a_p T + \varepsilon(p) T^2 \pmod{\lambda_\ell}.$$

This is the construction of §8.6 of Deligne–Serre, before they compare the representations obtained at two primes of
$L'$.

Proof. As $|G_\ell| \le A < \ell$, the order of $G_\ell$ is prime to $\ell$, and its exponent is at most $A$. By
[the lifting lemma](lifting-representations-of-groups-of-order-prime-to-l.md), the identity representation
$G_\ell \to \mathrm{GL}_2(\mathbb{F}_\ell)$ is the reduction of some $\tilde r \colon G_\ell \to \mathrm{GL}_2(\mathcal{O}_{\lambda_\ell})$, which is injective
because its reduction is. Put $\rho = \tilde r \circ \rho_\ell$. Then $\ker \rho = \ker \rho_\ell$, so $\rho$ is unramified wherever
$\rho_\ell$ is, in particular outside $N\ell$. For $p \nmid N\ell$ the element $F_{\rho,p}$ has order at most $A$, so its eigenvalues are
roots of unity of order at most $A$, which lie in $K$; hence $\det(1 - F_{\rho,p} T) \in Y$. Its reduction modulo $\lambda_\ell$ is
$\det(1 - F_{\rho_\ell,p} T)$, which is congruent to $1 - a_p T + \varepsilon(p) T^2$.

## Depends on

- [Hecke polynomials of a weight-one cusp form modulo λ_ℓ](hecke-polynomials-modulo-lambda.md), for $A$, the enlarged $K$ and $Y$
- [Representations modulo ℓ attached to a weight-one cuspidal eigenform](../../representations-mod-l-of-a-weight-one-cuspidal-eigenform.md), for $\rho_\ell$ and $G_\ell$

## Proof depends on

- [Lifting a representation of a finite group of order prime to ℓ to characteristic 0](lifting-representations-of-groups-of-order-prime-to-l.md), for $\tilde r$
- [Eigenvalues of ρ(g) are roots of unity of order dividing that of g](../../../../../../RepresentationTheory/finite-group-representations/characters-of-representations/has-eigenvalue-pow-order-of-eq-one.md), for the eigenvalues of $F_{\rho,p}$
- [Representations modulo ℓ attached to a weight-one cuspidal eigenform](../../representations-mod-l-of-a-weight-one-cuspidal-eigenform.md), for the congruence of $\det(1 - F_{\rho_\ell,p} T)$
- [Uniform bound on the images of the representations modulo ℓ](../../uniform-bound-on-the-images-of-the-representations-mod-l.md), for $|G_\ell| \le A$

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §8.6, p. 526, from "Soit L′ l'ensemble des l ∈ L tels
  que l > A" to "$\det(1 - F_{\rho,p}T) = 1 - a_pT + \varepsilon(p)T^2$ pour tout p ∤ Nl".
