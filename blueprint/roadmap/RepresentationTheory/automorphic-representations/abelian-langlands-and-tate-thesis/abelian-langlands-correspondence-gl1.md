# Abelian Langlands correspondence for GL₁

For any number field $K$, the global reciprocity isomorphism $r_K \colon C_K \xrightarrow{\sim} W_K^{\mathrm{ab}}$ induces a canonical bijection between continuous one-dimensional complex representations of $W_K$ and continuous quasicharacters of $\mathrm{GL}_1(K) \backslash \mathrm{GL}_1(\mathbb{A}_K)$ preserving all local and global $L$- and $\varepsilon$-factors.

Let $K$ be a number field with global Weil group $W_K$, idele class group $C_K = \mathrm{GL}_1(K) \backslash \mathrm{GL}_1(\mathbb{A}_K)$, and local Weil groups $W_{K_v}$ at all places $v$ of $K$. Fix a nontrivial continuous additive character $\psi = \prod_v \psi_v$ of $\mathbb{A}_K / K$.

**Theorem (Abelian Langlands correspondence for $\mathrm{GL}_1$).**

1. **Local correspondence.** At every place $v$ of $K$ (archimedean or non-archimedean), composition with the local reciprocity isomorphism $r_{K_v} \colon K_v^\times \xrightarrow{\sim} W_{K_v}^{\mathrm{ab}}$ defines a canonical bijection

    $$\mathrm{rec}_{1,v} \colon \mathrm{Hom}_{\mathrm{cont}}(\mathrm{GL}_1(K_v), \mathbb{C}^\times) \xrightarrow{\;\sim\;} \mathrm{Hom}_{\mathrm{cont}}(W_{K_v}, \mathbb{C}^\times), \qquad \chi_v \longmapsto \chi_v \circ r_{K_v}^{-1},$$

    under which $\chi_v$ is unramified at a finite place $v$ if and only if $\mathrm{rec}_{1,v}(\chi_v)$ is trivial on the inertia subgroup $I_{K_v}$, and the local Weil $L$- and $\varepsilon$-factors agree with the Tate local factors:

    $$L(s, \mathrm{rec}_{1,v}(\chi_v)) = L_v(s, \chi_v), \qquad \varepsilon(s, \mathrm{rec}_{1,v}(\chi_v), \psi_v) = \varepsilon(s, \chi_v, \psi_v).$$

2. **Global correspondence.** Composition with $r_K \colon C_K \xrightarrow{\sim} W_K^{\mathrm{ab}}$ defines a canonical bijection

    $$\mathrm{rec}_1 \colon \mathrm{Hom}_{\mathrm{cont}}(\mathrm{GL}_1(K) \backslash \mathrm{GL}_1(\mathbb{A}_K), \mathbb{C}^\times) \xrightarrow{\;\sim\;} \mathrm{Hom}_{\mathrm{cont}}(W_K, \mathbb{C}^\times), \qquad \chi \longmapsto \chi \circ r_K^{-1},$$

    that is locally compatible at every place $v$ (i.e. $\mathrm{rec}_1(\chi) \circ \iota_w = \mathrm{rec}_{1,v}(\chi_v)$) and matches the global completed Weil $L$-function and root number with the completed Hecke $L$-function of Tate's thesis:

    $$\Lambda(s, \mathrm{rec}_1(\chi)) = \Lambda(s, \chi), \qquad \varepsilon(s, \mathrm{rec}_1(\chi)) = \varepsilon(s, \chi).$$

    In particular, continuous finite-order characters of $\mathrm{Gal}(\bar{K}/K)$ correspond to finite-order idele class characters, yielding Artin's theorem that one-dimensional Artin $L$-functions equal Hecke $L$-functions and satisfy meromorphic continuation and functional equation.

Normalization note: because $\mathbb{C}^\times$ is abelian, every continuous homomorphism $W_K \to \mathbb{C}^\times$ factors uniquely through the Hausdorff abelianization $W_K^{\mathrm{ab}} = W_K / \overline{[W_K, W_K]}$; the geometric-Frobenius normalization of $r_{K_v}$ sends a uniformizer $\varpi_v$ to a geometric Frobenius element so that $\mathrm{rec}_{1,v}(\chi_v)(\mathrm{Frob}_v) = \chi_v(\varpi_v)$.

## Depends on

- [Global Weil group of a number field](global-weil-group-of-a-number-field.md), for the global Weil group $W_K$, its abelianization $C_K \cong W_K^{\mathrm{ab}}$, and local-global maps
- [Global functional equation and meromorphic continuation of Hecke L-functions](global-functional-equation-hecke-l-functions.md), for completed Hecke $L$-functions and global root numbers
- [Global reciprocity law](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/reciprocity-law/global-reciprocity-law.md), for global Artin reciprocity
- [Local class field theory: the local Artin map](../../../NumberTheory/p-adic-numbers/local-class-field-theory.md), for local Artin reciprocity

## Proof depends on

- [Global Weil group of a number field](global-weil-group-of-a-number-field.md), for the topological isomorphism $r_K \colon C_K \xrightarrow{\sim} W_K^{\mathrm{ab}}$ and compatibility with $r_{K_v}$
- [Global functional equation and meromorphic continuation of Hecke L-functions](global-functional-equation-hecke-l-functions.md), for the Euler product, meromorphic continuation, and functional equation of $\Lambda(s, \chi)$
- [Local functional equation of Tate's thesis](local-functional-equation-tate-thesis.md), for matching local Tate and Weil $L$- and $\varepsilon$-factors
- [Global reciprocity law](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/reciprocity-law/global-reciprocity-law.md), for identifying finite-order characters of $W_K$ with characters of $G_K^{\mathrm{ab}}$

## Sources

- J. Tate, "Number theoretic background", in *Automorphic Forms, Representations and L-Functions*, Proc. Sympos. Pure Math. 33, Part 2, AMS, 1979, pp. 3–26, §2.2 and §3.1–§3.4 ([AMS](https://www.ams.org/books/pspum/033.2/)).
- R. P. Langlands, "Problems in the theory of automorphic forms", in *Lectures in Modern Analysis and Applications III*, Lecture Notes in Math. 170, Springer, 1970, pp. 18–61, §1–§2 ([DOI](https://doi.org/10.1007/BFb0079065)).
- J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften 322, Springer, 1999, Chapter VII, §8 (Hecke $L$-series) and §10 (Artin $L$-series) ([DOI](https://doi.org/10.1007/978-3-662-03983-0)).
