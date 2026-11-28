# Completed unramified descent and Galois descent

1. **Galois descent.** Let $F'/F$ be a finite Galois extension of fields and $D'$ a finite-dimensional $F'$-vector space with a semilinear action of $\operatorname{Gal}(F'/F)$. Then the natural map $F' \otimes_F D'^{\operatorname{Gal}(F'/F)} \to D'$ is an isomorphism; equivalently, $H^1(\operatorname{Gal}(F'/F), \mathrm{GL}_d(F')) = 1$ for all $d \ge 1$. The same holds for an arbitrary Galois extension $F'/F$ when every element of $D'$ has an open stabilizer in $\operatorname{Gal}(F'/F)$, that is, for the discrete topology on $F'$.
2. **Completed unramified descent.** Let $R$ be a complete discrete valuation ring with residue field $k$, $k_s$ a separable closure of $k$, and $R' = \widehat{R^{\mathrm{un}}}$ the completion of the maximal unramified extension of $R$ with residue field $k_s$, with its canonical action of $G_k = \operatorname{Gal}(k_s/k)$ over $R$. Let $M$ be a finitely generated $R'$-module with a semilinear action of $G_k$ that is continuous for the natural topology of $M$. Then:
    - $M^{G_k}$ is a finitely generated $R$-module;
    - the natural map $\alpha_M \colon R' \otimes_R M^{G_k} \to M$ is an isomorphism, so $M^{G_k}$ has the same rank and invariant factors over $R$ as $M$ over $R'$;
    - the functor $M \mapsto M^{G_k}$ is exact, and $M^{G_k}$ is free over $R$ if and only if $M$ is free over $R'$.

With $R = \mathcal{O}_K$ for a $p$-adic field $K$, after inverting $p$: for an unramified continuous character $\eta \colon G_k \to \mathcal{O}_K^\times$, $\widehat{K^{\mathrm{un}}}(\eta) \cong \widehat{K^{\mathrm{un}}}$ as $\widehat{K^{\mathrm{un}}}$-vector spaces with semilinear $G_k$-action, so $C(\eta) \cong C$ as $C$-representations of $G_K$.

## Proof depends on

- for clause 1: Dedekind's independence of characters (Cartier's proof in Fontaine–Ouyang, Theorem 1.114), or the non-vanishing of discriminants of finite Galois extensions (the proof cited by Brinon–Conrad); the discrete case reduces to the finite case through a finite Galois subextension fixing a basis
- for clause 2: clause 1 for $k_s/k$ in the $\pi$-torsion case; additive Hilbert 90 for $G_k$ acting discretely on a finite-dimensional $k_s$-space ($H^1(G_k, M') = 0$ for $M' \cong k_s^n$, from the $\pi$-torsion case); faithful flatness of $R \to R'$; exactness of inverse limits on sequences of finite-length $R$-modules; and $\pi$-adic completeness with a successive approximation argument

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: (2.4.3), p. 20 (classical Galois descent for vector spaces, with a proof "resting on the non-vanishing of discriminants for finite Galois extensions", and its generalization under the discreteness hypothesis); Lemma 3.2.6 with its proof, pp. 36–37; proof of Theorem 14.3.4, pp. 254–255 (degree $0$: $C_K(\eta)^{G_K} = (\mathcal{O}_{\widehat{K^{\mathrm{un}}}}(\eta))^{G_k}[1/p]$ by Lemma 3.2.6, then ordinary Galois descent along $K'/K$; degree $1$: "$\widehat{K^{\mathrm{un}}}(\eta) \simeq \widehat{K^{\mathrm{un}}}$" and "$C_K(\eta) \simeq C_K$ in $\mathrm{Rep}_{C_K}(G_K)$").
- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  Theorem 1.114 (Hilbert's Theorem 90, for any Galois extension, finite or not, including $H^1(L/K, \mathrm{GL}_n(L)) = 1$), p. 45; Proposition 3.8, p. 67.
