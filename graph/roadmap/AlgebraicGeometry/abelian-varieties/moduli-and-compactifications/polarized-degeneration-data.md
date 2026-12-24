# Polarized degeneration data and Mumford's inverse construction

Let $R$ be a noetherian normal domain complete for the topology of a radical ideal $I$.
Write $S=\operatorname{Spec}R$, $S_0=\operatorname{Spec}(R/I)$ and
$\eta=\operatorname{Spec}(\operatorname{Frac}R)$. Consider the following two categories, with
isomorphisms preserving the indicated structures as arrows.

- A **polarized degeneration** consists of a semi-abelian scheme $G/S$ with abelian generic
  fibre and a polarization $\lambda_\eta$ of $G_\eta$. Over $S_0$ there must be an exact sequence
  $0\to T_0\to G_{S_0}\to A_0\to 0$ with $A_0$ an abelian scheme and $T_0$ a torus that splits
  over a finite étale cover of $S_0$.
- A **polarized degeneration datum** consists of a polarized abelian scheme $(A,\lambda_A)$
  over $S$, étale lattices $X,Y$ of the same finite rank over $S$, an injection
  $\phi:Y\hookrightarrow X$ with finite cokernel, and homomorphisms $c:X\to A^\vee$ and
  $c^\vee:Y\to A$ satisfying $\lambda_A c^\vee=c\phi$. Here $X$ is the character sheaf of
  the torus in the extension of $A$ classified by $c$ (Lan uses the negative of pushout).
  The last entry is a trivialization $\tau$ of the biextension
  $(c^\vee\times c)^*\mathcal P_{A,\eta}^{-1}$ on $(Y\times_S X)_\eta$, where
  $\mathcal P_A$ is the Poincaré bundle on $A\times_S A^\vee$. Thus the trivialization
  respects addition in both variables. Its pullback along $1_Y\times\phi$ must be symmetric
  under interchange of the two copies of $Y$, using the symmetry induced by $\lambda_A$.
  After a finite étale cover making the lattices constant, each $\tau(y,\phi(y))$ must extend
  over the base as a section of the corresponding inverse Poincaré line and must vanish
  modulo $I$ for $y\ne 0$.

**Theorem.** The generalized Mumford construction from polarized degeneration data to polarized
degenerations is an equivalence of categories. Its quasi-inverse associates degeneration data
to $(G,\lambda_\eta)$. In this association one computes $\tau$ using an auxiliary ample
cubical line bundle as in Lan's Definition 4.2.1.1 inducing a positive multiple of
$\lambda_\eta$ on the generic fibre.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md)
- [Dual abelian scheme](../abelian-schemes/dual-abelian-scheme.md), for the dual and the Poincaré bundle
- [Polarization](../rigidity-line-bundles-and-duality/polarization.md)
- [Homomorphisms and Lie algebras of semi-abelian schemes](../abelian-schemes/homomorphisms-and-lie-algebras-of-semi-abelian-schemes.md), for the notion of semi-abelian scheme

## Proof depends on

- [Homomorphisms and Lie algebras of semi-abelian schemes](../abelian-schemes/homomorphisms-and-lie-algebras-of-semi-abelian-schemes.md), part 1, for extension of the generic polarization to the semi-abelian dual
- [Grothendieck's existence theorem](../deformations-and-p-divisible-groups/grothendieck-existence-theorem.md), part 3, for algebraization of the formal quotient with its ample line bundle

## Expansion

Separate the Raynaud extension and its dual, the extraction of periods by Fourier expansions of
theta functions, and independence of the auxiliary ample line bundle. For the inverse, separate
relatively complete models, quotients by the period lattice on the infinitesimal thickenings,
functoriality and the verification of the two quasi-inverse identities.

## Sources

- K.-W. Lan, [*Arithmetic compactifications of PEL-type Shimura varieties*](https://www.kwlan.org/articles/cpt-PEL-type-thesis.pdf),
  Harvard PhD thesis (2008), submitted version: §4.1, Definitions 4.2.1.1, 4.2.1.4 and 4.2.1.7,
  Definitions 4.4.1–4.4.2, 4.4.6 and 4.4.9, Remark 4.4.7 and Theorem 4.4.18 (polarized case).
- K.-W. Lan, [*Arithmetic compactifications of PEL-type Shimura varieties*](https://www.kwlan.org/articles/cpt-PEL-type-thesis-revision.pdf),
  Harvard PhD thesis (2008), revision of 14 March 2021: Definitions 3.1.1.4–3.1.1.5,
  §4.1, Definition 4.2.1.1, pp. 212–213 (symmetry, positivity and pairing conventions),
  §§4.3–4.4, in particular Remark 4.4.3, Definitions 4.4.6 and 4.4.8 and Theorem 4.4.16;
  §4.5, in particular Proposition 4.5.2.15 (algebraization).
