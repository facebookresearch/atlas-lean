# Potential automorphy theorem for regular algebraic polarized Galois representations

Every regular algebraic polarized $\ell$-adic Galois representation of a totally real or CM field that is potentially diagonalizable at $\ell$ and satisfies oddness and residual adequacy becomes automorphic over a finite Galois totally real or CM extension, yielding meromorphic continuation and Sato–Tate.

Let $F$ be a CM (or totally real) number field, let $n \ge 1$ be an integer, and let $\ell$ be a prime. Let $\rho \colon G_F \to \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ be a continuous $\ell$-adic Galois representation that is:

- **unramified** outside finitely many places and **potentially diagonalizable** (e.g. crystalline in the Fontaine–Laffaille range) at every place above $\ell$, with **regular** (distinct) Hodge–Tate weights at every embedding $F \hookrightarrow \overline{\mathbb{Q}}_\ell$;
- **polarized** (essentially conjugate self-dual: $\rho^c \cong \rho^\vee \otimes \mu$ for a character $\mu$ of $G_{F^+}$ with fixed parity sign) and **odd** (matching the sign condition of regular algebraic polarized cuspidal representations);
- **residually adequate** (its mod-$\ell$ reduction $\bar{\rho}$ restricted to $G_{F(\zeta_\ell)}$ satisfies the Barnet-Lamb–Gee–Geraghty–Taylor adequacy condition, which holds in particular for $\ell \ge 2(n + 1)$ and irreducible image).

**Theorem (Potential automorphy: Taylor; Barnet-Lamb–Gee–Geraghty–Taylor).**

1. **Potential automorphy.** Given any finite Galois extension $F^{\mathrm{avoid}}/F$, there exists a finite Galois CM (resp. totally real) extension $F'/F$, linearly disjoint from $F^{\mathrm{avoid}}$ over $F$, such that the restriction $\rho|_{G_{F'}}$ is **automorphic**: there exists a regular algebraic polarized cuspidal automorphic representation $\Pi$ of $\mathrm{GL}_n(\mathbb{A}_{F'})$ whose associated $\ell$-adic Galois representation is isomorphic to $\rho|_{G_{F'}}$.
2. **Analytic consequences (Brauer induction + solvable base change).** Consequently, the $L$-function $L(s, \rho)$ admits a meromorphic continuation to $\mathbb{C}$ and satisfies the expected functional equation; applied to all symmetric powers $\mathrm{Sym}^m(\rho_E)$ of a non-CM elliptic curve $E$ over a totally real field $F$, this proves the **Sato–Tate conjecture** (equidistribution of Frobenius angles with respect to $\frac{2}{\pi}\sin^2 \theta\,d\theta$).

## Expansion

Break into: (1) construction of Dwork-type / Calabi–Yau families of varieties over totally real fields whose cohomology realizes prescribed mod-$\ell$ Galois representations at one fiber and an induced (hence automorphic) representation at another; (2) Moret-Bailly's local-global point-finding theorem (problèmes de Skolem) producing a totally real/CM extension $F'/F$ where the family acquires a rational point realizing both residual congruences simultaneously; (3) higher-rank Taylor–Wiles–Kisin automorphy lifting (Barnet-Lamb–Gee–Geraghty–Taylor Theorem 2.1.1) transporting automorphy across the congruence; and (4) Brauer's induction theorem plus Arthur–Clozel cyclic base change to deduce meromorphic continuation of $L(s, \rho)$ and the Sato–Tate equidistribution theorem.

## Depends on

- [Taylor–Wiles–Kisin patching and R = T modularity lifting theorem](taylor-wiles-kisin-patching-and-r-equals-t.md), for $R = \mathbb{T}$ automorphy lifting once residual automorphy holds over $F'$
- [Base change and automorphic induction for GLₙ](../automorphic-representations-of-gl-n/base-change-and-automorphic-induction-for-gl-n.md), for cyclic base change of $\mathrm{GL}_n$ used to descend analytic properties via Brauer induction
- [Algebraic automorphic representations and Clozel's purity lemma](../automorphic-representations-of-gl-n/algebraic-automorphic-representations-and-clozel-purity.md), for regular algebraic automorphic representations and Clozel purity
- [Galois representations attached to polarized regular algebraic cuspidal representations over CM fields](../../../NumberTheory/algebraic-number-theory/galois-representations/galois-representations-attached-to-polarized-cuspidal-representations.md), for the Galois representations attached to regular algebraic polarized cuspidal representations

## Proof depends on

- [Taylor–Wiles–Kisin patching and R = T modularity lifting theorem](taylor-wiles-kisin-patching-and-r-equals-t.md), for lifting residual automorphy across the Moret-Bailly point
- [Base change and automorphic induction for GLₙ](../automorphic-representations-of-gl-n/base-change-and-automorphic-induction-for-gl-n.md), for solvable base change and automorphic induction of the starting fiber
- [Galois representations attached to polarized regular algebraic cuspidal representations over CM fields](../../../NumberTheory/algebraic-number-theory/galois-representations/galois-representations-attached-to-polarized-cuspidal-representations.md), for matching the automorphic and geometric Galois representations

## Sources

- T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor, "Potential automorphy and change of weight", Ann. of Math. (2) 179 (2014), 501–609, Theorem A and Theorem 4.5.1 ([DOI](https://doi.org/10.4007/annals.2014.179.2.3)).
- T. Barnet-Lamb, D. Geraghty, M. Harris, and R. Taylor, "A family of Calabi–Yau varieties and potential automorphy II", Publ. RIMS 47 (2011), 29–98, Theorem B (Sato–Tate conjecture) ([DOI](https://doi.org/10.2977/PRIMS/31)).
- M. Harris, N. Shepherd-Barron, and R. Taylor, "A family of Calabi–Yau varieties and potential automorphy", Ann. of Math. (2) 171 (2010), 779–813 ([DOI](https://doi.org/10.4007/annals.2010.171.2.3)).
- P. B. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. V. Le Hung, J. Newton, P. Scholze, R. Taylor, and J. A. Thorne, "Potential automorphy over CM fields", Ann. of Math. (2) 197 (2023), 897–1113 ([DOI](https://doi.org/10.4007/annals.2023.197.3.1)).
