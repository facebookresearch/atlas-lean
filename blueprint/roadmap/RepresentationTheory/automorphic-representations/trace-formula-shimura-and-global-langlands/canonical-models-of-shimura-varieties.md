# Existence and uniqueness of canonical models of Shimura varieties

Every Shimura variety $\mathrm{Sh}(G, X)$ admits a unique canonical model over its reflex field $E(G, X)$ on which the Galois action on special points is governed by the Shimura–Deligne reciprocity map from global class field theory.

Let $(G, X)$ be a Shimura datum with reflex field $E = E(G, X) \subset \mathbb{C}$. A **special pair** $(T, x) \subset (G, X)$ consists of a $\mathbb{Q}$-torus $T \subset G$ and a point $x \in X$ whose homomorphism $h_x \colon \mathbb{S} \to G_{\mathbb{R}}$ factors through $T_{\mathbb{R}}$; its cocharacter $\mu_x \colon \mathbb{G}_{m,\mathbb{C}} \to T_{\mathbb{C}}$ is defined over a finite extension $E(x) \supset E$ (the reflex field of $(T, x)$). Composing $\mathrm{Res}_{E(x)/\mathbb{Q}}(\mu_x)$ with the norm map defines the **reciprocity homomorphism**

$$r(T, x) \colon \mathbb{A}_{E(x)}^\times \longrightarrow T(\mathbb{A}_f).$$

A **canonical model** of the projective system $\mathrm{Sh}(G, X) = \varprojlim_K \mathrm{Sh}_K(G, X)$ over $E$ is a projective system of algebraic varieties $\mathrm{Sh}_K(G, X)_E$ over $E$ equipped with a continuous right $G(\mathbb{A}_f)$-action and a $G(\mathbb{A}_f)$-equivariant isomorphism $\mathrm{Sh}(G, X)_E \otimes_E \mathbb{C}$ with $\mathrm{Sh}(G, X)_{\mathbb{C}}$ such that for every special pair $(T, x)$ and every $a \in G(\mathbb{A}_f)$, the special point $[x, a]$ is defined over $E(x)^{\mathrm{ab}}$ and every $\sigma \in \mathrm{Gal}(E(x)^{\mathrm{ab}}/E(x))$ acts by

$$\sigma([x, a]) = \bigl[x,\; r(T, x)(s)\,a\bigr],$$

where $s \in \mathbb{A}_{E(x)}^\times$ maps to $\sigma$ under the global Artin reciprocity map (normalized to send local uniformizers to geometric Frobenius elements).

**Theorem (Existence and uniqueness of canonical models: Shimura, Deligne, Borovoi, Milne).** For every Shimura datum $(G, X)$, a canonical model of $\mathrm{Sh}(G, X)$ over $E(G, X)$ exists and is unique up to unique $G(\mathbb{A}_f)$-equivariant isomorphism over $E(G, X)$.

## Expansion

Break into: (1) definition of special pairs $(T, x)$, the reflex norm $r(T, x)$, and uniqueness of canonical models via Zariski density of special points (Deligne 1971); (2) existence for Siegel modular varieties ($G = \mathrm{GSp}_{2g}$) as fine moduli spaces of polarized abelian varieties with level structure; (3) Deligne's theorem extending existence to Shimura varieties of Hodge and abelian type via embeddings into Siegel space and connected Shimura varieties (Deligne 1979); and (4) Milne's and Borovoi's proof of Langlands's conjugation conjecture establishing canonical models for all remaining (including exceptional) Shimura data.

## Depends on

- [Shimura datum and complex Shimura variety](shimura-datum-and-shimura-variety.md), for the Shimura datum $(G, X)$, reflex field $E(G, X)$, and complex system $\mathrm{Sh}_K(G, X)$
- [Global reciprocity law](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/reciprocity-law/global-reciprocity-law.md), for the global Artin reciprocity law governing Galois actions on special points

## Proof depends on

- [Shimura datum and complex Shimura variety](shimura-datum-and-shimura-variety.md), for the density of special points and Hecke action of $G(\mathbb{A}_f)$
- [Global reciprocity law](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/reciprocity-law/global-reciprocity-law.md), for the reciprocity law on CM points and abelian class field theory

## Sources

- P. Deligne, "Travaux de Shimura", Séminaire Bourbaki, Exp. 389, Lecture Notes in Math. 244, Springer, 1971, pp. 123–165, §5 ([Numdam](https://www.numdam.org/item/SB_1970-1971__13__123_0/)).
- P. Deligne, "Variétés de Shimura: interprétation modulaire, et techniques de construction de modèles canoniques", Proc. Sympos. Pure Math. 33, Part 2, AMS, 1979, pp. 247–289, Théorème 2.7.21 ([AMS](https://www.ams.org/books/pspum/033.2/)).
- J. S. Milne, "Canonical models of (mixed) Shimura varieties and automorphic vector bundles", in *Automorphic Forms, Shimura Varieties, and L-Functions*, Vol. I, Academic Press, 1990, pp. 283–414, Theorem II.5.5 ([WorldCat](https://search.worldcat.org/title/20852725)).
