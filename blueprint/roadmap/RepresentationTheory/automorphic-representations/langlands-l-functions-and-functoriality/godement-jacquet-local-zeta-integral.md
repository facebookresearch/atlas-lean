# Godement–Jacquet local zeta integral for GLₙ

For an irreducible admissible representation $\pi$ of $\mathrm{GL}_n(F)$ over a local field $F$, a matrix coefficient $f$ of $\pi$, and a Schwartz–Bruhat function $\Phi$ on $M_n(F)$, the Godement–Jacquet local zeta integral integrates $\Phi(g) f(g) \lvert \det g \rvert_F^{s + (n-1)/2}$ over $\mathrm{GL}_n(F)$.

Let $F$ be a local field (archimedean or non-archimedean) with normalized absolute value $\lvert \cdot \rvert_F$, and let $n \ge 1$ be an integer. Denote by $M_n(F)$ the additive locally compact vector space of $n \times n$ matrices over $F$, and by $\mathcal{S}(M_n(F))$ its space of Schwartz–Bruhat functions (locally constant compactly supported functions if $F$ is non-archimedean; classical Schwartz functions on $M_n(F)$ if $F$ is archimedean). Fix a bi-invariant Haar measure $dg$ on $\mathrm{GL}_n(F)$, and let $\psi \colon F \to \mathbb{C}^\times$ be a nontrivial unitary additive character defining the self-dual additive Haar measure $dX$ on $M_n(F)$ and Fourier transform

$$\widehat{\Phi}(Y) = \int_{M_n(F)} \Phi(X)\,\psi\bigl(\mathrm{Tr}(XY)\bigr)\,dX, \qquad \Phi \in \mathcal{S}(M_n(F)).$$

Let $(\pi, V)$ be an irreducible admissible representation of $\mathrm{GL}_n(F)$ (smooth if $F$ is non-archimedean; an admissible $(\mathfrak{g}, K)$-module / Casselman–Wallach globalization if $F$ is archimedean) with contragredient $(\tilde{\pi}, \tilde{V})$. A **matrix coefficient** of $\pi$ is a function $f(g) = \langle \tilde{v}, \pi(g)v \rangle$ with $v \in V$ and $\tilde{v} \in \tilde{V}$; its dual matrix coefficient is $\check{f}(g) = f(g^{-1})$, which is a matrix coefficient of $\tilde{\pi}$.

**Definition (Godement–Jacquet local zeta integral).** For $\Phi \in \mathcal{S}(M_n(F))$, a matrix coefficient $f$ of $\pi$, and $s \in \mathbb{C}$, the **Godement–Jacquet local zeta integral** is

$$Z(\Phi, s, f) = \int_{\mathrm{GL}_n(F)} \Phi(g)\,f(g)\,\lvert \det g \rvert_F^{s + (n-1)/2}\,dg,$$

defined wherever the integral converges absolutely.

Normalization and special case: when $n = 1$, $M_1(F) = F$, $(n-1)/2 = 0$, every irreducible admissible representation is a quasicharacter $\chi$ of $F^\times$, and $Z(\Phi, s, \chi)$ coincides identically with Tate's local zeta integral $Z(\Phi, \chi, s)$. The shift $(n-1)/2$ aligns the center of symmetry of the functional equation at $s \leftrightarrow 1 - s$ because $dg$ is proportional to $\lvert \det g \rvert_F^{-n}\,dX$ on $\mathrm{GL}_n(F) \subset M_n(F)$.

## Depends on

- [Smooth and admissible representations of p-adic groups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md), for irreducible admissible representations and matrix coefficients over non-archimedean fields
- [Admissible representations of real reductive groups](../../reductive-groups-over-local-fields/representations-of-real-reductive-groups/admissible-representations-of-real-reductive-groups.md), for admissible representations over archimedean local fields
- [Local zeta integral](../../../NumberTheory/not-yet-classified/tate-local/local-zeta.md), for the $n = 1$ local zeta integral specialization

## Proof depends on

- [Smooth and admissible representations of p-adic groups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md), for smooth matrix coefficients and contragredients
- [Admissible representations of real reductive groups](../../reductive-groups-over-local-fields/representations-of-real-reductive-groups/admissible-representations-of-real-reductive-groups.md), for matrix coefficients of archimedean admissible representations
- [Local zeta integral](../../../NumberTheory/not-yet-classified/tate-local/local-zeta.md), for the measure relation between $M_n(F)$ and $\mathrm{GL}_n(F)$

## Sources

- R. Godement and H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Math. 260, Springer, 1972, Part I, §1–§3, pp. 1–35 ([DOI](https://doi.org/10.1007/BFb0070263)).
- H. Jacquet, "Principal L-functions of the linear group", in *Automorphic Forms, Representations and L-Functions*, Proc. Sympos. Pure Math. 33, Part 2, AMS, 1979, pp. 63–86, §1–§2 ([AMS](https://www.ams.org/books/pspum/033.2/)).
