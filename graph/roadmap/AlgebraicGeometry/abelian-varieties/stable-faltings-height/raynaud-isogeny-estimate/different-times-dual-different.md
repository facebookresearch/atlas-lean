# Different of an isogeny and of its dual

Let $K$ be a number field or a local field as in [Extension of an isogeny to Néron
models](extension-of-an-isogeny-to-neron-models.md), with ring of integers $\mathcal{O}$. Let $u_K
\colon A \to B$ be an [isogeny](../../isogenies-of-abelian-schemes.md) of
[abelian varieties](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over $K$,
$u'_K \colon B^\vee \to A^\vee$ the dual isogeny between the [dual abelian
varieties](../../dual-abelian-variety.md), and $d$ the common degree of $u_K$ and $u'_K$. Extend them
to homomorphisms $u \colon \mathcal{A} \to \mathcal{B}$ and $u' \colon \mathcal{B}' \to \mathcal{A}'$
of the Néron models over $\mathcal{O}$, where $\mathcal{A}'$ and $\mathcal{B}'$ are the Néron models
of $A^\vee$ and $B^\vee$. Then their [differents](different-of-an-isogeny.md) satisfy

$$\mathcal{D}_u\, \mathcal{D}_{u'} = (d) .$$

In particular $\mathcal{D}_u \supseteq (d)$.

If $A$ has good reduction, so has $A^\vee$, and $u$ and $u'$ are finite and flat with finite flat
kernels Cartier dual to each other; Raynaud notes that the theorem then follows from Moret-Bailly's
*Pinceaux de variétés abéliennes*, appendix, Proposition 9. The theorem is local on
$\operatorname{Spec} \mathcal{O}$, so it suffices to prove it over a local field.

## Expansion

- Prove that for $K$ a local field with perfect residue field and $\widehat{\mathcal{O}}^{\mathrm{nr}}$ the completion of a maximal unramified extension of $\mathcal{O}$, the different of the extension to Néron models of $u_K \otimes_K \operatorname{Frac}(\widehat{\mathcal{O}}^{\mathrm{nr}})$ is $\mathcal{D}_u \widehat{\mathcal{O}}^{\mathrm{nr}}$ (used without proof in Raynaud, *Hauteurs et isogénies*, §2.2, p. 208).

## Depends on

- [Different of an isogeny](different-of-an-isogeny.md)
- [Dual abelian variety](../../dual-abelian-variety.md), for $A^\vee$, $B^\vee$ and the dual isogeny
- [Extension of an isogeny to Néron models](extension-of-an-isogeny-to-neron-models.md), for $u$
  and $u'$
- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties

## Proof depends on

- [Different of an isogeny and of its dual over an algebraically closed residue field](different-times-dual-different-algebraically-closed-residue-field.md)

## Informally uses

- [Finite locally free group schemes and Cartier
  duality](../../deformations-and-p-divisible-groups/finite-locally-free-group-schemes-and-cartier-duality.md),
  for Tate's duality between $M_K$ and its Cartier dual (§2.4) and for the good reduction case

## Sources

- M. Raynaud, *Hauteurs et isogénies*, Exposé VII, Astérisque 127 (1985), 199–234,
  <http://www.numdam.org/item/AST_1985__127__199_0/>: §2.1, p. 206 (the setting), Théorème 2.1.1 and
  Remarque 2.1.2, p. 207 (with the reduction to a local field); §§2.2–2.4, pp. 208–212 (the proof:
  Lemme 2.2.1, p. 209; the geometric proof, pp. 209–210; the arithmetic proof, pp. 210–212);
  bibliography, pp. 233–234 (references [1] Bégueri, [4] Greenberg, [8] Moret-Bailly, [10], [13] and
  [14] Serre, [15] Tate).
