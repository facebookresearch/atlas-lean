# Structure of the rings of periods

The constructions and structure theorems for Fontaine's rings of periods that the proofs of the pages on
$p$-adic Hodge theory use, following Fontaine–Ouyang, Chapters 1 and 4–9. Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$ (for instance a finite extension of $\mathbb{Q}_p$) and $C$ the completion of $\bar K$.

The folder has pages for:

1. the Galois invariants of $C$ and the descent statements that Sen's theory of $C$-representations and the proofs
   of the [Tate–Sen theorem](../tate-sen-theorem.md) use, that theorem itself not being part of this folder: Ax's
   approximation lemma and the Ax–Sen–Tate theorem $C^H = \hat L$ for a closed subgroup $H$ of $G_K$ and
   $L = \bar K^H$ (Fontaine–Ouyang, §4.1.2, Propositions 4.3 and 4.9; Brinon–Conrad, Proposition 2.1.2); the
   inflation–restriction sequence in degree $1$ for continuous $1$-cocycles (Fontaine–Ouyang, §1.5, Proposition 1.113),
   and, for a finite Galois extension $K'/K$ and a $C$-representation $W$ of $G_K$, the restriction isomorphism
   $H^1_{\mathrm{cont}}(G_K, W) \cong H^1_{\mathrm{cont}}(G_{K'}, W)^{\mathrm{Gal}(K'/K)}$ onto the $\mathrm{Gal}(K'/K)$-invariants of the
   cohomology of the subgroup, the cohomology of the finite group $\mathrm{Gal}(K'/K)$ vanishing in positive degrees on
   $\mathbb{Q}$-vector spaces (Brinon–Conrad, proof of Theorem 14.3.4);
   and completed unramified descent for finitely generated modules over the completion of the maximal unramified
   extension with a continuous semilinear action of the absolute Galois group of the residue field (Brinon–Conrad,
   Lemma 3.2.6), which identifies $C(\eta)$ with $C$ as $C$-representations of $G_{K'}$ for a continuous character $\eta$
   of $G_K$ and a finite Galois extension $K'/K$ over which $\eta$ is unramified, with ordinary Galois descent along
   $K'/K$ for $K'$-vector spaces with a $K'$-semilinear action of $\mathrm{Gal}(K'/K)$;
2. the ring $R$ and its properties, the map $\theta$, the element $t$ and the ring $A_{\mathrm{cris}}$ (Chapter 5,
   Definition 5.4, Theorem 5.5; §6.2, Propositions 6.11, 6.19, 6.22; §7.1.1–7.1.3, Definitions 7.1, 7.3, Propositions
   7.4–7.8), and Fontaine's logarithm (§7.1.4): the series (7.12) on $U_R^1 = \{x \in R : v(x - 1) \ge 1\}$, which does
   not apply to all units of $R$, its extension (7.13) to $U_R^+ = 1 + \mathfrak{m}_R$ by division by powers of $p$, its
   extension (7.14) to $R^\times = \bar k^\times \times U_R^+$ by ignoring the factor in $\bar k^\times$, its extension to
   $(\operatorname{Frac} R)^\times$ through $u = \log[\varpi]$ (7.15), Definition 7.11, Lemma 7.12 and Proposition 7.14
   ($u$ is transcendental);
3. the exact sequences $0 \to \mathbb{Q}_p(r) \to \operatorname{Fil}^r B_{\mathrm{cris}} \xrightarrow{p^{-r}\varphi - 1} B_{\mathrm{cris}} \to 0$
   for $r \in \mathbb{Z}$, and their analogues for $B_{\mathrm{cris}}^+$ with $r \ge 0$ (§7.2.3, Theorem 7.26 (2)–(3));
4. the Frobenius eigenspaces $P^+_{h,d} = (B_{\mathrm{cris}}^+)^{\varphi^h = p^d}$, which are $\mathbb{Q}_p$-vector spaces and
   not rings in general ($t \in P^+_{1,1}$, while $t^2 \in P^+_{1,2}$), with $B_e = B_{\mathrm{cris}}^{\varphi = 1}$
   (Definition 7.27, Theorem 7.28 (1)–(3)), Colmez's fundamental lemma and Lubin–Tate elements (§7.4, Theorem 7.41,
   Propositions 7.42–7.46), and the ring $B_e$ as an almost Euclidean, hence principal ideal, domain
   (Definition 7.50, Proposition 7.51, Theorem 7.53);
5. the Dieudonné–Manin classification of $\varphi$-modules over $K_0$ and the slope filtration of a $\varphi$-module by
   its Newton slopes, which Fontaine–Ouyang call its Harder–Narasimhan filtration (Theorem 8.25, Corollary 8.26,
   Proposition 8.27, Lemmas 8.28–8.29, Corollary 8.30, Propositions 8.31–8.33); these concern the underlying
   $\varphi$-module, not the filtered $(\varphi, N)$-module;
6. the proofs of Fontaine's and Colmez–Fontaine's theorems (Chapter 9: §9.1, §9.2 with the reduction of Theorem B,
   §9.3, and §§9.4–9.5, the reduction to $t_H = 0$ and the end of the proof).

## Pages

- [Sen's theory of C-representations](sen-theory/README.md)
- [Fontaine's ring R, θ and B_dR^+](ring-r-and-b-dr/README.md)
- [A_cris, B_cris and Fontaine's logarithm](a-cris-and-b-cris/README.md)
- [Frobenius eigenspaces of B_cris^+ and the ring B_e](frobenius-eigenspaces-of-b-cris-plus.md)
- [The Lubin–Tate formal group over Z_{p^h} and the eigenspaces P^+_{h,1}](lubin-tate-formal-groups.md)
- [Lubin–Tate elements in B_cris^+](lubin-tate-elements.md)
- [Steps of the proof of Colmez's Fundamental Lemma](colmez-fundamental-lemma-steps.md)
- [Colmez's Fundamental Lemma](colmez-fundamental-lemma.md)
- [B_e is an almost Euclidean, hence principal ideal, domain](b-e-is-a-principal-ideal-domain.md)
- [Fontaine's equivalence for étale φ-modules](fontaine-etale-phi-module-equivalence.md)
- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md)
- [Left continuity of the slope filtration](left-continuity-of-the-slope-filtration.md)
- [Purity of the graded pieces of the slope filtration](purity-of-the-graded-pieces-of-the-slope-filtration.md)
- [Harder–Narasimhan filtration of a φ-module over K_0](harder-narasimhan-filtration-of-a-phi-module.md)
- [Exactness of the slope filtration](exactness-of-the-slope-filtration.md)
- [Dieudonné–Manin classification of φ-modules over K_0](dieudonne-manin-classification.md)
- [Fontaine–Ouyang's proof that weakly admissible implies admissible](proofs-of-fontaine-and-colmez-fontaine-theorems.md)

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.5, Chapters 4–9, at the locators above.
- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: Proposition 2.1.2 (the Ax–Sen–Tate theorem), the proof of
  Theorem 14.3.4 (the restriction isomorphism in degree $1$), Lemma 3.2.6 (completed unramified descent).
