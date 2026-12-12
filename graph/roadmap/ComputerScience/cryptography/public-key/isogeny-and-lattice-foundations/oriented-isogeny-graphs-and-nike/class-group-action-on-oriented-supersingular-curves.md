# Class group action on primitive oriented supersingular elliptic curves

For an imaginary quadratic order $\mathcal{O}$ of conductor prime to $p$ in which $p$ does not split, the ideal class group $\mathrm{Cl}(\mathcal{O})$ acts freely on the set $\mathrm{SS}_{\mathcal{O}}^{\mathrm{pr}}$ of isomorphism classes of primitively $\mathcal{O}$-oriented supersingular curves, with one orbit if $p$ ramifies in $K$ and two orbits if $p$ is inert.

Let $p$ be a prime and let $\mathcal{O}$ be an order in an imaginary quadratic field $K$ such that $p$ does not split in $K$ and $p$ does not divide the conductor of $\mathcal{O}$. Let $\mathrm{SS}_{\mathcal{O}}^{\mathrm{pr}}$ denote the finite set of isomorphism classes of primitively $\mathcal{O}$-oriented supersingular elliptic curves $(E, \iota)$ over $\overline{\mathbb{F}}_p$.

For any invertible integral $\mathcal{O}$-ideal $\mathfrak{a}$ of norm coprime to $p$, define the kernel subgroup

$$
E[\iota(\mathfrak{a})] = \bigcap_{\alpha \in \mathfrak{a}} \ker(\iota(\alpha)) \subseteq E(\overline{\mathbb{F}}_p),
$$

and let $\phi_{\mathfrak{a}} : E \to E / E[\iota(\mathfrak{a})]$ be the corresponding separable isogeny of degree $N(\mathfrak{a})$. Setting $[\mathfrak{a}] \star (E, \iota) = (E / E[\iota(\mathfrak{a})], (\phi_{\mathfrak{a}})_* \iota)$ defines an action of the ideal class group $\mathrm{Cl}(\mathcal{O})$ on $\mathrm{SS}_{\mathcal{O}}^{\mathrm{pr}}$ such that:

1. The action of $\mathrm{Cl}(\mathcal{O})$ on $\mathrm{SS}_{\mathcal{O}}^{\mathrm{pr}}$ is **free** (every stabilizer is trivial).
2. If $p$ ramifies in $K$, the action is **transitive** (so $\#\mathrm{SS}_{\mathcal{O}}^{\mathrm{pr}} = h(\mathcal{O})$). If $p$ is inert in $K$, $\mathrm{SS}_{\mathcal{O}}^{\mathrm{pr}}$ splits into precisely **two orbits** exchanged by the $p$-power Frobenius $(E, \iota) \mapsto (E^{(p)}, \iota^{(p)})$ (so $\#\mathrm{SS}_{\mathcal{O}}^{\mathrm{pr}} = 2h(\mathcal{O})$).

When $\mathcal{O} = \mathbb{Z}[\sqrt{-p}]$ (with $p \equiv 3 \pmod{4}$), this recovers the CSIDH class group action on $\mathbb{F}_p$-rational supersingular curves.

## Depends on

- [Oriented supersingular elliptic curve and primitive orientation](oriented-supersingular-elliptic-curve.md)
- [The CSIDH class group action on F_p-rational supersingular curves](../supersingular-isogenies-and-quaternion-orders/csidh-group-action.md)

## Proof depends on

- [Oriented supersingular elliptic curve and primitive orientation](oriented-supersingular-elliptic-curve.md)

## Expansion

Break down into: (1) Deuring lifting of a primitively $\mathcal{O}$-oriented supersingular curve to a CM elliptic curve over a number field with $\operatorname{End}(\tilde{E}) \cong \mathcal{O}$; (2) preservation of primitivity under $\phi_{\mathfrak{a}}$ for $p \nmid N(\mathfrak{a})$; (3) Eichler's optimal embedding theorem counting embeddings $\mathcal{O} \hookrightarrow \mathcal{O}_E$ across maximal orders of $B_{p,\infty}$, yielding $h(\mathcal{O})$ or $2h(\mathcal{O})$.

## Sources

- H. Onuki, "On oriented supersingular elliptic curves", *Finite Fields and Their Applications* **69** (2021), 101777, [doi:10.1016/j.ffa.2020.101777](https://doi.org/10.1016/j.ffa.2020.101777), Proposition 3.3 and Theorem 3.4.
- L. Colò and D. Kohel, "Orienting supersingular isogeny graphs", *Journal of Mathematical Cryptology* **14** (2020), 414–437, [doi:10.1515/jmc-2019-0034](https://doi.org/10.1515/jmc-2019-0034), Theorem 3.5.
