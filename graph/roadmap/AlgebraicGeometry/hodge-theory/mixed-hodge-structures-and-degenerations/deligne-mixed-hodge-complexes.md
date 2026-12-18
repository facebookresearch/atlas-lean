# Deligne's cohomological mixed Hodge complexes

A cohomological mixed Hodge complex packages a rational filtered complex and a bifiltered complex sheaf complex whose weight-graded pieces are pure Hodge complexes; its hypercohomology carries a canonical mixed Hodge structure with $E_1$-degenerating Hodge and $E_2$-degenerating weight spectral sequences.

Let $X$ be a topological space. A **cohomological pure Hodge complex** of weight $m \in \mathbb{Z}$ on $X$ consists of a bounded-below complex $K_{\mathbb{Q}} \in D^+(X, \mathbb{Q})$, a filtered bounded-below complex $(K_{\mathbb{C}}, F^\bullet) \in D^+F(X, \mathbb{C})$, and an isomorphism $\alpha : K_{\mathbb{Q}} \otimes_{\mathbb{Q}} \mathbb{C} \xrightarrow{\sim} K_{\mathbb{C}}$ in $D^+(X, \mathbb{C})$ such that:

- for every $k \in \mathbb{Z}$, $\mathbb{H}^k(X, K_{\mathbb{Q}})$ is finite-dimensional and $(\mathbb{H}^k(X, K_{\mathbb{Q}}), F^\bullet)$ is a pure rational Hodge structure of weight $k + m$;
- the Hodge spectral sequence $E_1^{p,q} = \mathbb{H}^{p+q}(X, \mathrm{Gr}_F^p K_{\mathbb{C}}) \Rightarrow \mathbb{H}^{p+q}(X, K_{\mathbb{C}})$ degenerates at $E_1$.

A **cohomological mixed Hodge complex** (CMHC) on $X$ is a triple $((K_{\mathbb{Q}}, W_\bullet), (K_{\mathbb{C}}, W_\bullet, F^\bullet), \alpha)$ where $(K_{\mathbb{Q}}, W_\bullet) \in D^+F(X, \mathbb{Q})$, $(K_{\mathbb{C}}, W_\bullet, F^\bullet) \in D^+F_2(X, \mathbb{C})$, and $\alpha : (K_{\mathbb{Q}}, W_\bullet) \otimes \mathbb{C} \xrightarrow{\sim} (K_{\mathbb{C}}, W_\bullet)$ is a filtered quasi-isomorphism, such that for every $m \in \mathbb{Z}$ the weight-graded piece $(\mathrm{Gr}^W_m K_{\mathbb{Q}}, (\mathrm{Gr}^W_m K_{\mathbb{C}}, F^\bullet), \mathrm{Gr}^W_m \alpha)$ is a cohomological pure Hodge complex of weight $m$.

**Deligne's Mixed Hodge Complex Theorem (Deligne 1974, Theorem 8.1.9).** For every cohomological mixed Hodge complex on $X$:

1. For every $k \in \mathbb{Z}$, the hypercohomology $\mathbb{H}^k(X, K_{\mathbb{Q}})$ with the shifted weight filtration $W[k]_m = W_{m-k}$ and the Hodge filtration $F^\bullet$ induced by $K_{\mathbb{C}}$ is a rational mixed Hodge structure.
2. The Hodge spectral sequence ${}_F E_1^{p,q} = \mathbb{H}^{p+q}(X, \mathrm{Gr}_F^p K_{\mathbb{C}}) \Rightarrow \mathbb{H}^{p+q}(X, K_{\mathbb{C}})$ degenerates at $E_1$.
3. The weight spectral sequence ${}_W E_1^{p,q} = \mathbb{H}^{p+q}(X, \mathrm{Gr}^W_{-p} K_{\mathbb{Q}}) \Rightarrow \mathbb{H}^{p+q}(X, K_{\mathbb{Q}})$ degenerates at $E_2$, and its differential $d_1$ is a morphism of pure Hodge structures.

## Depends on

- [Strictness of morphisms of mixed Hodge structures](strictness-of-morphisms-of-mixed-hodge-structures.md)
- [Frölicher $E_1$-degeneration and the $\partial\bar\partial$-lemma](../kahler-hodge-theory/frolicher-degeneration-and-ddbar-lemma.md)

## Proof depends on

- [Strictness of morphisms of mixed Hodge structures](strictness-of-morphisms-of-mixed-hodge-structures.md)
- [Frölicher $E_1$-degeneration and the $\partial\bar\partial$-lemma](../kahler-hodge-theory/frolicher-degeneration-and-ddbar-lemma.md)

## Sources

- P. Deligne, *Théorie de Hodge, III*, [Publ. Math. IHÉS 44 (1974), 5–77](https://doi.org/10.1007/BF02685881), §8.1, Definition 8.1.5 and Theorem 8.1.9.
- C. A. M. Peters and J. H. M. Steenbrink, [*Mixed Hodge Structures*](https://doi.org/10.1007/978-3-540-77017-6), Ergebnisse der Mathematik 52, Springer, 2008, §3.3, Definition 3.16 and Theorem 3.18.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §8.3.2–§8.3.3.
