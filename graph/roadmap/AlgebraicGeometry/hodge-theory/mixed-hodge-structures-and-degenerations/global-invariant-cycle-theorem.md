# Deligne's global invariant cycle theorem

For a smooth projective morphism $f : \mathcal{X} \to S$ of smooth complex algebraic varieties and any smooth compactification $\bar{\mathcal{X}}$ of $\mathcal{X}$, every monodromy-invariant cohomology class on a fiber $X_s$ is the restriction of a global cohomology class on $\bar{\mathcal{X}}$.

Let $f : \mathcal{X} \to S$ be a smooth projective morphism of smooth connected complex algebraic varieties, fix a base point $s \in S$ with fiber $X_s = f^{-1}(s)$, and let $j : \mathcal{X} \hookrightarrow \bar{\mathcal{X}}$ be an open immersion into a smooth proper (e.g., projective) complex algebraic variety $\bar{\mathcal{X}}$.

**Theorem (Deligne 1971, Theorem 4.1.1).** For every integer $k \ge 0$, the composite restriction map

$$H^k(\bar{\mathcal{X}}, \mathbb{Q}) \xrightarrow{\;j^*\;} H^k(\mathcal{X}, \mathbb{Q}) \longrightarrow H^0(S, R^k f_* \mathbb{Q}) = H^k(X_s, \mathbb{Q})^{\pi_1(S, s)}$$

is surjective. Equivalently, every cohomology class on the fiber $X_s$ invariant under the global monodromy action of $\pi_1(S, s)$ extends to a global cohomology class on the smooth compactification $\bar{\mathcal{X}}$.

The proof combines Deligne's degeneration at $E_2$ of the Leray spectral sequence $E_2^{p,q} = H^p(S, R^q f_* \mathbb{Q}) \Rightarrow H^{p+q}(\mathcal{X}, \mathbb{Q})$ (Deligne 1968, Theorem 1.5, deduced from Hard Lefschetz on the fibers, yielding surjectivity of $H^k(\mathcal{X}, \mathbb{Q}) \to H^0(S, R^k f_* \mathbb{Q})$) with strictness of morphisms of mixed Hodge structures: since $H^k(X_s, \mathbb{Q})$ is pure of weight $k$, the image of $H^k(\mathcal{X}, \mathbb{Q})$ equals the image of $W_k H^k(\mathcal{X}, \mathbb{Q}) = \operatorname{im}(H^k(\bar{\mathcal{X}}, \mathbb{Q}) \to H^k(\mathcal{X}, \mathbb{Q}))$. As an immediate corollary, $H^k(X_s, \mathbb{Q})^{\pi_1(S,s)}$ is a sub-Hodge structure of $H^k(X_s, \mathbb{Q})$ independent of $s \in S$.

## Depends on

- [Deligne's mixed Hodge structure on smooth quasi-projective varieties](deligne-mhs-on-smooth-open-varieties.md)
- [Strictness of morphisms of mixed Hodge structures](strictness-of-morphisms-of-mixed-hodge-structures.md)
- [Deligne's theorem of the fixed part and semisimplicity of monodromy](../variations-of-hodge-structure/deligne-theorem-of-the-fixed-part-and-semisimplicity.md)
- [Hard Lefschetz theorem for compact Kähler manifolds](../kahler-hodge-theory/hard-lefschetz-theorem-for-kahler-manifolds.md)

## Proof depends on

- [Deligne's mixed Hodge structure on smooth quasi-projective varieties](deligne-mhs-on-smooth-open-varieties.md)
- [Strictness of morphisms of mixed Hodge structures](strictness-of-morphisms-of-mixed-hodge-structures.md)
- [Deligne's theorem of the fixed part and semisimplicity of monodromy](../variations-of-hodge-structure/deligne-theorem-of-the-fixed-part-and-semisimplicity.md)
- [Hard Lefschetz theorem for compact Kähler manifolds](../kahler-hodge-theory/hard-lefschetz-theorem-for-kahler-manifolds.md)
- [Lefschetz Decomposition Wanted](../../../CategoryTheory/triangulated-categories/lefschetz-decomposition/deligne-lefschetz-decomposition.md)

## Sources

- P. Deligne, *Théorie de Hodge, II*, [Publ. Math. IHÉS 40 (1971), 5–57](https://doi.org/10.1007/BF02684692), §4.1, Theorem 4.1.1.
- P. Deligne, *Théorème de Lefschetz et critères de dégénérescence de suites spectrales*, [Publ. Math. IHÉS 35 (1968), 107–126](https://doi.org/10.1007/BF02698925), Theorem 1.5 and Corollary 2.4.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, II*](https://doi.org/10.1017/CBO9780511615177), Cambridge Studies in Advanced Mathematics 77, Cambridge University Press, 2003, §4.3.2, Theorem 4.24.
- C. A. M. Peters and J. H. M. Steenbrink, [*Mixed Hodge Structures*](https://doi.org/10.1007/978-3-540-77017-6), Ergebnisse der Mathematik 52, Springer, 2008, §10.2, Theorem 10.11.
