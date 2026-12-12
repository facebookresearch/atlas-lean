# Characteristic variety of a coherent $\mathcal{D}_X$-module

For a coherent $\mathcal{D}_X$-module $\mathcal{M}$ on a smooth complex variety or manifold $X$, the characteristic variety $\operatorname{Ch}(\mathcal{M}) \subseteq T^*X$ is the cotangent support of the associated graded module of any good filtration $F_\bullet \mathcal{M}$; it is independent of the good filtration and additive on short exact sequences.

Let $\pi \colon T^*X \to X$ be the cotangent projection. Given a good filtration $F_\bullet \mathcal{M}$ on an open set $U \subseteq X$, set

$$
\widetilde{\operatorname{gr}}^F \mathcal{M} = \mathcal{O}_{T^*U} \otimes_{\pi^{-1} \operatorname{gr}^F \mathcal{D}_U} \pi^{-1} \operatorname{gr}^F \mathcal{M},
$$

and define its local characteristic variety as

$$
\operatorname{Ch}(\mathcal{M})|_U = \operatorname{supp}(\widetilde{\operatorname{gr}}^F \mathcal{M}) \subseteq T^*U.
$$

**Theorem.**

1. **Independence of good filtration.** Any two good filtrations $F, F'$ on $\mathcal{M}$ satisfy

$$
F_{k - k_0} \mathcal{M} \subseteq F'_k \mathcal{M} \subseteq F_{k + k_0} \mathcal{M}
$$

locally for some integer $k_0 \ge 0$; consequently, $\operatorname{Ch}(\mathcal{M})$ (and more sharply the characteristic cycle $\operatorname{CC}(\mathcal{M}) = \sum_i m_i [Z_i]$ counting generic multiplicities along irreducible components) is independent of the choice of good filtration, gluing globally to a closed $\mathbb{C}^\times$-conic subvariety $\operatorname{Ch}(\mathcal{M}) \subseteq T^*X$.

2. **Exactness and zero test.** For every short exact sequence $0 \to \mathcal{M}' \to \mathcal{M} \to \mathcal{M}'' \to 0$ of coherent $\mathcal{D}_X$-modules,

$$
\operatorname{Ch}(\mathcal{M}) = \operatorname{Ch}(\mathcal{M}') \cup \operatorname{Ch}(\mathcal{M}'').
$$

Moreover, $\operatorname{Ch}(\mathcal{M}) = \emptyset$ if and only if $\mathcal{M} = 0$, and for a cyclic module $\mathcal{M} = \mathcal{D}_X / \mathcal{D}_X P$ ($P \neq 0$), $\operatorname{Ch}(\mathcal{M}) = \{\sigma(P) = 0\}$.

## Depends on

- [Coherence of $\mathcal{D}_X$ and existence of good filtrations](existence-of-good-filtrations.md)
- [Good Filtration](../../not-yet-classified/geometric-dmodule-filtrations/good-filtration.md)

## Proof depends on

- [Coherence of $\mathcal{D}_X$ and existence of good filtrations](existence-of-good-filtrations.md)
- [Sheaf of linear differential operators $\mathcal{D}_X$ and order filtration](sheaf-of-differential-operators-and-order-filtration.md)

## Sources

- Ryoshi Hotta, Kiyoshi Takeuchi, and Toshiyuki Tanisaki, *D-Modules, Perverse Sheaves, and Representation Theory*, Progress in Mathematics 236, Birkhäuser, 2008, Section 2.2 (Proposition 2.2.1 and Corollary 2.2.4), [DOI: 10.1007/978-0-8176-4523-6](https://doi.org/10.1007/978-0-8176-4523-6).
- Masaki Kashiwara, *D-Modules and Microlocal Calculus*, Translations of Mathematical Monographs 217, American Mathematical Society, 2003, Section 2.2, [DOI: 10.1090/mmono/217](https://doi.org/10.1090/mmono/217).
