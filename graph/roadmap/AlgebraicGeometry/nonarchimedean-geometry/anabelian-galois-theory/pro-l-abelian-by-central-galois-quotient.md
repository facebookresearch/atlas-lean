# Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$

For a field $F$ and prime $\ell \neq \operatorname{char}(F)$, the maximal pro-$\ell$ abelian-by-central Galois quotient is $\mathcal{G}_F^c = \mathcal{G}_F / [\mathcal{G}_F, [\mathcal{G}_F, \mathcal{G}_F]]$, whose commutator bracket encodes degree-two mod-$\ell$ Galois cohomology.

Let $F$ be a field and let $\ell$ be a prime with $\ell \neq \operatorname{char}(F)$. Let $\mathcal{G}_F = G_F(\ell)$ be the maximal pro-$\ell$ quotient of the absolute Galois group $G_F = \operatorname{Gal}(F_s / F)$ (equivalently, $\operatorname{Gal}(F(\ell)/F)$ for the maximal pro-$\ell$ Galois extension $F(\ell)/F$). Define the closed lower central series subgroups $\mathcal{G}_F^{(1)} = \mathcal{G}_F$, $\mathcal{G}_F^{(2)} = \overline{[\mathcal{G}_F, \mathcal{G}_F]}$, and $\mathcal{G}_F^{(3)} = \overline{[\mathcal{G}_F, \mathcal{G}_F^{(2)}]}$.

1. The **maximal pro-$\ell$ abelian Galois quotient** is $\mathcal{G}_F^a = \mathcal{G}_F / \mathcal{G}_F^{(2)}$. When $\mu_{\ell^\infty} \subseteq F^\times$ (for instance, when $F$ contains an algebraically closed subfield $k$), Kummer theory gives a canonical Pontryagin duality $\mathcal{G}_F^a \cong \operatorname{Hom}(F^\times, \mathbb{Z}_\ell(1))$.
2. The **maximal pro-$\ell$ abelian-by-central** (or **two-step nilpotent**) **Galois quotient** is $\mathcal{G}_F^c = \mathcal{G}_F / \mathcal{G}_F^{(3)}$, fitting in the central extension

$$1 \longrightarrow \Delta_F \longrightarrow \mathcal{G}_F^c \longrightarrow \mathcal{G}_F^a \longrightarrow 1, \qquad \Delta_F = \mathcal{G}_F^{(2)} / \mathcal{G}_F^{(3)}.$$

Lifting elements of $\mathcal{G}_F^a$ to $\mathcal{G}_F^c$ and taking commutators yields a well-defined continuous alternating $\mathbb{Z}_\ell$-bilinear pairing $[\cdot, \cdot] : \mathcal{G}_F^a \times \mathcal{G}_F^a \to \Delta_F$.

## Depends on

- [Kummer theory for abelian extensions of exponent dividing n](../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/kummer-theory.md)

## Proof depends on

None.

## Sources

- Fedor A. Bogomolov, *On two conjectures in birational algebraic geometry*, in *Algebraic Geometry and Analytic Geometry* (Tokyo, 1990), ICM-90 Satellite Conference Proceedings, Springer, 1991, pp. 26–52 ([doi:10.1007/978-4-431-68172-4_2](https://doi.org/10.1007/978-4-431-68172-4_2)), Section 1, pp. 26–30.
- Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*, Geometric and Functional Analysis 18 (2008), no. 2, 400–462 ([doi:10.1007/s00039-008-0665-8](https://doi.org/10.1007/s00039-008-0665-8)), Section 2, pp. 404–408.
- Florian Pop, *On the birational anabelian program initiated by Bogomolov I*, Inventiones Mathematicae 187 (2012), no. 3, 511–533 ([doi:10.1007/s00222-011-0331-x](https://doi.org/10.1007/s00222-011-0331-x)), Section 1, pp. 512–515.
