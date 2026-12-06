# Harvey's curve complex of a surface

Harvey's curve complex $\mathcal{C}(S)$ of an orientable surface $S = S_{g, n}$ with complexity $\xi(S) = 3g - 3 + n \ge 1$ is the simplicial flag complex of isotopy classes of essential simple closed curves with simplices given by pairwise disjoint collections (or minimal-intersection pairs when $\xi(S) = 1$).

Let $S = S_{g, n}$ be a connected orientable surface of genus $g$ with $n$ punctures, and define its **complexity** by $\xi(S) = 3g - 3 + n$.

**Definition (Curve complex $\mathcal{C}(S)$ — Harvey, 1981).**

1. (**Sporadic Farey cases, $\xi(S) = 1$, plus $T^2$ by convention.**) For the once-punctured torus $S_{1, 1}$ and the four-times-punctured sphere $S_{0, 4}$ (where $\xi(S) = 1$ and no two distinct essential curves are disjoint), as well as for the closed torus $T^2$ (where $\xi(T^2) = 0$) by standard convention, $\mathcal{C}(S)$ is the $1$-dimensional **Farey graph** whose vertices are isotopy classes of essential simple closed curves and whose edges join pairs with minimal possible intersection ($i(\alpha, \beta) = 1$ on $S_{1, 1}$ and $T^2$; $i(\alpha, \beta) = 2$ on $S_{0, 4}$), quasi-isometric to the dual $(2, 3)$-biregular tree of $\mathrm{PSL}_2(\mathbb{Z})$.
2. (**General case, $\xi(S) \ge 2$.**) $\mathcal{C}(S)$ is the abstract simplicial flag complex whose vertices are isotopy classes of essential simple closed curves on $S$ and whose $k$-simplices are sets $\{\alpha_0, \dots, \alpha_k\}$ of $k + 1$ distinct classes admitting pairwise disjoint representatives ($i(\alpha_r, \alpha_s) = 0$ for all $r \ne s$). Its dimension is $\xi(S) - 1$ (maximal simplices correspond to **pants decompositions** of $S$).

The mapping class group $\mathrm{Mod}(S)$ acts naturally on $\mathcal{C}(S)$ by simplicial isometries (preserving the graph distance $d_{\mathcal{C}}$ on the $1$-skeleton $\mathcal{C}^{(1)}(S)$). For every surface with $\xi(S) \ge 1$, $\mathcal{C}(S)$ is connected (Farb–Margalit, Theorem 4.3), locally infinite (infinitely many curves disjoint from any given curve when $\xi(S) \ge 2$), and has infinite diameter (as a consequence of Masur–Minsky, Proposition 4.6).

## Depends on

- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)
- [Geometric and algebraic intersection numbers on a surface](geometric-and-algebraic-intersection-numbers.md)

## Proof depends on

None.

## Sources

- W. J. Harvey, *Boundary structure of the modular group*, in *Riemann Surfaces and Related Topics: Proceedings of the 1978 Stony Brook Conference*, Annals of Mathematics Studies 97, Princeton University Press, 1981, 245–251, [DOI 10.1515/9781400881550-019](https://doi.org/10.1515/9781400881550-019).
- Howard A. Masur and Yair N. Minsky, *Geometry of the complex of curves I: Hyperbolicity*, Inventiones Mathematicae 138 (1999), 103–149, [DOI 10.1007/s002220050343](https://doi.org/10.1007/s002220050343), Section 2 and Proposition 4.6.
- Benson Farb and Dan Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series 49, Princeton University Press, 2012, [publisher catalog](https://press.princeton.edu/books/hardcover/9780691147949/a-primer-on-mapping-class-groups), Chapter 4, Section 4.1 (Theorem 4.3).
