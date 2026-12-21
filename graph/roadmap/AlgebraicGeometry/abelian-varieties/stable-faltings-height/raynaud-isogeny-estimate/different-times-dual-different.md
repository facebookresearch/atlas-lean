# Different of an isogeny and of its dual

Let $K$ be a number field or a local field as in [Extension of an isogeny to Néron
models](extension-of-an-isogeny-to-neron-models.md), with ring of integers $\mathcal{O}$. Let $u_K
\colon A \to B$ be an [isogeny](../../isogenies-of-abelian-schemes.md) of
[abelian varieties](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over $K$,
$u'_K \colon B^\vee \to A^\vee$ the dual isogeny between the [dual abelian
varieties](../../rigidity-line-bundles-and-duality/dual-abelian-variety.md), and $d$ the common degree of $u_K$ and $u'_K$. Extend them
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

This node is still to be broken down. A good expansion states and links the local proof of
*Hauteurs et isogénies*, §§2.2–2.4, pp. 208–212, over a local field $K$ with residue field $k$ of
characteristic $p$, uniformizer $\pi$ and valuation $v$ with $v(\pi) = 1$:

- the reduction to an algebraically closed residue field, by passing to the completion of a maximal
  unramified extension of $\mathcal{O}$ (§2.2, p. 208);
- Greenberg's functor of level $n$ on $\mathcal{O}_n = \mathcal{O} / \pi^n \mathcal{O}$-schemes,
  the pro-algebraic groups $\underline{\mathcal{A}} = \varprojlim \underline{\mathcal{A}_n}$ over $k$ with
  $\mathcal{A}(\mathcal{O}) = \underline{\mathcal{A}}(k)$, and their compatibility with finite étale
  and maximal unramified extensions (§2.2, pp. 208–209);
- the exact sequence $0 \to \underline{\mathcal{M}} \to \underline{\mathcal{A}} \to
  \underline{\mathcal{B}} \to \underline{S} \to 0$ of pro-algebraic groups and Lemme 2.2.1:
  $\underline{S}$ is quasi-algebraic of dimension $v(\mathcal{D}_u)$, from the snake lemma applied to
  $\pi^n \operatorname{Lie}$ and the exponential, with $\operatorname{Coker} \operatorname{Lie}(u)$ of
  length $v(\mathcal{D}_u)$; dually $\dim \underline{S}' = v(\mathcal{D}_{u'})$ (p. 209);
- the geometric proof for $k$ algebraically closed (§2.3, pp. 209–210): Galois cohomology of
  $0 \to M_K \to A \to B \to 0$, the exact sequence $0 \to \underline{S}(k) \to H^1(K, M_K) \to T
  \to 0$ with $T = \operatorname{Ker}(H^1(K, A) \to H^1(K, B))$, and Bégueri's results ($H^1(K,
  M_K)$ quasi-algebraic of dimension $v(d)$, Théorème 4.3.3; $H^1(K, A)$ ind-algebraic, 8.1.1; $H^1(K,
  A) \cong \operatorname{Ext}^1(\underline{\mathcal{A}'}, \mathbb{Q}/\mathbb{Z})$, 8.3.6), with which
  $\dim T = \dim \underline{S}'$ and so $v(d) = v(\mathcal{D}_u) + v(\mathcal{D}_{u'})$;
- or the arithmetic proof for $k$ finite with $q$ elements (§2.4, pp. 210–212): Tate's local
  duality for finite group schemes and for abelian varieties, the exact sequence (5) over the
  unramified extensions $K_r$, $\log_q \# \operatorname{Coker}(\mathcal{A}(\mathcal{O}_r) \to
  \mathcal{B}(\mathcal{O}_r)) = r\, v(\mathcal{D}_u) + c$ for $r \gg 0$, with Lang's theorem for the
  Galois cohomology of connected pro-algebraic groups over the residue fields, and the comparison of
  the growth in $r$ on both sides.

## Depends on

- [Different of an isogeny](different-of-an-isogeny.md)
- [Dual abelian variety](../../rigidity-line-bundles-and-duality/dual-abelian-variety.md), for $A^\vee$, $B^\vee$ and the dual isogeny
- [Extension of an isogeny to Néron models](extension-of-an-isogeny-to-neron-models.md), for $u$
  and $u'$
- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties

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
