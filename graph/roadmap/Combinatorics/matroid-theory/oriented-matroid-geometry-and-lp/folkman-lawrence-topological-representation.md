# Folkman–Lawrence topological representation theorem

Essential simple signed piecewise-linear arrangements of $(r - 2)$-pseudospheres in $S^{r-1}$, up to PL equivalence, are in canonical bijection with rank-$r$ simple oriented matroids via the sign vectors of their cells.

Let $r \ge 1$ be an integer and let $E$ be a finite set. To every essential signed PL [pseudosphere arrangement](pseudosphere-arrangements.md) $\mathcal{A} = (S_e)_{e \in E}$ in $S^{r-1}$, associate the sign-vector family

$$
\mathcal{L}(\mathcal{A}) = \{\sigma_{\mathcal{A}}(p) : p \in S^{r-1}\} \cup \{0\} \subseteq \{+, -, 0\}^E.
$$

Then:

1. $\mathcal{L}(\mathcal{A})$ is the [covector system](../oriented-matroid-axioms-and-duality/covector-and-tope-axioms.md) of a rank-$r$ loop-free oriented matroid $M(\mathcal{A})$ on $E$, which is simple if and only if $\mathcal{A}$ is simple ($S_e \neq S_f$ for all distinct $e, f \in E$).
2. Conversely, every rank-$r$ simple oriented matroid $M$ on $E$ arises as $M(\mathcal{A})$ for an essential simple signed PL arrangement $\mathcal{A}$ of $(r - 2)$-pseudospheres in $S^{r-1}$ (and every rank-$r$ loop-free oriented matroid arises when repeated or antiparallel pseudospheres are allowed).
3. Two essential signed PL arrangements $\mathcal{A}, \mathcal{A}'$ on $E$ in $S^{r-1}$ satisfy $\mathcal{L}(\mathcal{A}) = \mathcal{L}(\mathcal{A}')$ if and only if $\mathcal{A}$ and $\mathcal{A}'$ are PL equivalent.

Consequently, $\mathcal{A} \mapsto \mathcal{L}(\mathcal{A})$ induces a bijection between PL equivalence classes of essential simple signed PL arrangements of $(r - 2)$-pseudospheres in $S^{r-1}$ and rank-$r$ simple oriented matroids on $E$.

## Expansion

A complete expansion breaks this umbrella theorem into modular sub-results from Björner–Las Vergnas–Sturmfels–White–Ziegler Chapters 4–5 and Bokowski–King–Mock-Tributsch–Streinu (2005):

- **Big face lattice and rank grading of $\mathcal{L}(M)$** (BLSWZ §4.1): establish the graded lattice structure of $(\mathcal{L}(M) \cup \{\hat{1}\}, \le)$ of length $r + 1$, its lower and upper intervals $[0, X]$ and $[X, \hat{1}) \cong \mathcal{L}(M \setminus \underline{X})$, and zero-restricted subposets $\mathcal{L}(M / A)$.
- **Shellability of the covector poset** (BLSWZ §4.3, Edmonds–Mandel Theorem 4.3.3): establish shellability of $\mathcal{L}(M)$ and its order complex $\Delta(\mathcal{L}(M) \setminus \{0\})$.
- **PL sphere realization of the order complex** (BLSWZ §4.7, Proposition 4.7.26): prove that $\Delta(\mathcal{L}(M) \setminus \{0\}) \cong_{\mathrm{PL}} S^{r-1}$ and that each equator subcomplex $\Delta(\{X \in \mathcal{L}(M) \setminus \{0\} : X(e) = 0\})$ is PL homeomorphic to $S^{r-2}$.
- **Arrangements-to-covectors converse and PL uniqueness** (BLSWZ §5.2, Theorem 5.2.1): prove that the sign vectors of any essential signed PL pseudosphere arrangement satisfy (L0)–(L3) and that identical covector sets imply PL equivalence of arrangements.

## Depends on

- [Covector, vector, and tope axioms for oriented matroids](../oriented-matroid-axioms-and-duality/covector-and-tope-axioms.md)
- [Pseudosphere arrangements](pseudosphere-arrangements.md)

## Proof depends on

- [Covector, vector, and tope axioms for oriented matroids](../oriented-matroid-axioms-and-duality/covector-and-tope-axioms.md)
- [Deletion and contraction minors of oriented matroids](../oriented-matroid-axioms-and-duality/deletion-and-contraction-minors.md)
- [Pseudosphere arrangements](pseudosphere-arrangements.md)

## Sources

- Jon Folkman and Jim Lawrence, "Oriented matroids", *Journal of Combinatorial Theory, Series B* 25(2) (1978), 199–236, §3, Theorem 14, <https://doi.org/10.1016/0095-8956(78)90039-4>.
- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §§4.3 and 5.2, Theorem 5.2.1, <https://doi.org/10.1017/CBO9780511586507>.
- Jürgen Bokowski, Simon King, Susanne Mock-Tributsch, and Ileana Streinu, "The Topological Representation of Oriented Matroids", *Discrete & Computational Geometry* 33(4) (2005), 645–668, <https://doi.org/10.1007/s00454-005-1164-4>.
