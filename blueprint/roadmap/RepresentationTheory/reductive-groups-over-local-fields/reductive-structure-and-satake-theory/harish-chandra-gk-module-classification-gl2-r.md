# Classification of irreducible (𝔤, K)-modules of GL₂(ℝ)

Every irreducible admissible $(\mathfrak{gl}_2(\mathbb{C}), \mathrm{O}(2))$-module of $\mathrm{GL}_2(\mathbb{R})$ is isomorphic to a finite-dimensional representation, an irreducible principal series, a discrete series representation $D_k$ of weight $k \ge 2$, or a limit of discrete series of weight $1$.

Let $G = \mathrm{GL}_2(\mathbb{R})$, let $K = \mathrm{O}(2)$ be its standard maximal compact subgroup with identity component $K^0 = \mathrm{SO}(2)$, and let $\mathfrak{g} = \mathfrak{gl}_2(\mathbb{C})$ be the complexified Lie algebra of $G$. For two continuous characters $\chi_1, \chi_2 \colon \mathbb{R}^\times \to \mathbb{C}^\times$ written $\chi_j(t) = \mathrm{sgn}(t)^{\epsilon_j} \lvert t \rvert^{s_j}$ ($\epsilon_j \in \{0, 1\}$, $s_j \in \mathbb{C}$), let $\mathcal{B}(\chi_1, \chi_2)$ denote the $(\mathfrak{g}, K)$-module of $K$-finite vectors in the normalized principal series $i_{G, B}(\chi_1 \otimes \chi_2)$.

**Theorem (Classification of irreducible $(\mathfrak{gl}_2(\mathbb{C}), \mathrm{O}(2))$-modules).**

1. **Reducibility criterion.** The $(\mathfrak{g}, K)$-module $\mathcal{B}(\chi_1, \chi_2)$ is reducible if and only if $s_1 - s_2 \in \mathbb{Z} \setminus \{0\}$ and $s_1 - s_2 \equiv \epsilon_1 - \epsilon_2 + 1 \pmod 2$, i.e. $\chi_1 \chi_2^{-1}(t) = |t|^m \mathrm{sgn}(t)^{m+1}$ for some nonzero integer $m$ (up to swapping $\chi_1$ and $\chi_2$, $|t|^{k-1}\mathrm{sgn}(t)^k = t^{k-1}\mathrm{sgn}(t)$ for an integer $k \ge 2$).
2. **Discrete series $D_k$.** When $\chi_1 \chi_2^{-1}(t) = |t|^{k-1}\mathrm{sgn}(t)^k$ with integer $k \ge 2$ (equivalently $t^{k-1}\mathrm{sgn}(t)$), $\mathcal{B}(\chi_1, \chi_2)$ has length $2$: its unique irreducible infinite-dimensional subrepresentation is the **discrete series** $(\mathfrak{g}, K)$-module $D_k(\chi_1, \chi_2)$ (whose $\mathrm{SO}(2)$-weights are $\{\pm k, \pm(k+2), \pm(k+4), \dots\}$ each with multiplicity $1$), and its quotient is an irreducible finite-dimensional representation of dimension $k - 1$.
3. **Limit of discrete series ($k = 1$).** When $\chi_1 \chi_2^{-1} = \mathrm{sgn}$ (so $s_1 = s_2$ and $\epsilon_1 \ne \epsilon_2$), $\mathcal{B}(\chi_1, \chi_2)$ is irreducible as a $(\mathfrak{g}, \mathrm{O}(2))$-module (splitting into two irreducible $(\mathfrak{g}, \mathrm{SO}(2))$-modules of lowest weights $\pm 1$) and is called a **limit of discrete series** of weight $1$.
4. **Exhaustiveness.** Every irreducible admissible $(\mathfrak{g}, K)$-module of $\mathrm{GL}_2(\mathbb{R})$ is isomorphic to one of: (a) an irreducible finite-dimensional representation; (b) an irreducible principal series $\mathcal{B}(\chi_1, \chi_2)$ (including weight-$1$ limits of discrete series), uniquely determined up to swapping $\chi_1$ and $\chi_2$; or (c) a discrete series $D_k(\chi_1, \chi_2)$ of weight $k \ge 2$ (matching the archimedean component of a holomorphic weight-$k$ cusp form).

Boundary check: using Bump's normalization of the Casimir operator $\Delta$ (Bump §2.2), the Casimir eigenvalue on $\mathcal{B}(\chi_1, \chi_2)$ with $s_1 + s_2 = 0$ is $\frac{1}{4} - \left(\frac{s_1 - s_2}{2}\right)^2$, and on $D_k$ (unitary central character) is $\frac{k}{2}(1 - \frac{k}{2})$, matching the weight-$k$ hyperbolic Laplacian eigenvalue.

## Depends on

- [Harish-Chandra modules](../representations-of-real-reductive-groups/harish-chandra-modules.md), for $(\mathfrak{g}, K)$-modules and admissibility
- [Harish-Chandra's classification of the discrete series](../representations-of-real-reductive-groups/harish-chandra-discrete-series-classification.md), for discrete series representations of real reductive groups
- [Characters, principal series and the Langlands classification for real reductive groups](../representations-of-real-reductive-groups/principal-series-of-real-reductive-groups.md), for principal series and Langlands classification of real reductive groups

## Proof depends on

- [Harish-Chandra modules](../representations-of-real-reductive-groups/harish-chandra-modules.md), for $\mathrm{SO}(2)$-weight decompositions and raising/lowering operators in $\mathfrak{gl}_2(\mathbb{C})$
- [Characters, principal series and the Langlands classification for real reductive groups](../representations-of-real-reductive-groups/principal-series-of-real-reductive-groups.md), for Casselman's subrepresentation theorem embedding every irreducible $(\mathfrak{g}, K)$-module into a principal series
- [Harish-Chandra's classification of the discrete series](../representations-of-real-reductive-groups/harish-chandra-discrete-series-classification.md), for identifying the subrepresentations $D_k$ as discrete series

## Sources

- D. Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997, §2.2 and §2.5 (Casimir operator and classification of $(\mathfrak{gl}_2, \mathrm{O}(2))$-modules) ([DOI](https://doi.org/10.1017/CBO9780511609572)).
- H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Math. 114, Springer, 1970, Chapter I, §5, Theorem 5.11 ([DOI](https://doi.org/10.1007/BFb0058988)).
- A. W. Knapp, *Representation Theory of Semisimple Groups*, Princeton Mathematical Series 36, Princeton University Press, 1986, Chapter II, §5 ([DOI](https://doi.org/10.1515/9781400883974)).
