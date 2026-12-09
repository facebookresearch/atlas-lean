# Strictness of morphisms of mixed Hodge structures

The category of rational mixed Hodge structures is abelian, every morphism is strictly compatible with both the weight filtration $W_\bullet$ and the Hodge filtration $F^\bullet$, and taking graded quotients $\mathrm{Gr}^W_m$ and $\mathrm{Gr}_F^p$ is exact.

Let $H = (H_{\mathbb{Q}}, W_\bullet, F^\bullet)$ and $H' = (H'_{\mathbb{Q}}, W'_\bullet, F'^\bullet)$ be rational mixed Hodge structures, and let $f : H \to H'$ be a morphism of mixed Hodge structures, meaning a $\mathbb{Q}$-linear map $f : H_{\mathbb{Q}} \to H'_{\mathbb{Q}}$ such that $f(W_m H_{\mathbb{Q}}) \subseteq W'_m H'_{\mathbb{Q}}$ and $f_{\mathbb{C}}(F^p H_{\mathbb{C}}) \subseteq F'^p H'_{\mathbb{C}}$ for all $m, p \in \mathbb{Z}$.

**Theorem (Deligne 1971, Theorem 2.3.5).**

1. **Deligne bigrading.** Every mixed Hodge structure $(H_{\mathbb{Q}}, W_\bullet, F^\bullet)$ admits a unique functorial canonical bigrading $H_{\mathbb{C}} = \bigoplus_{p,q \in \mathbb{Z}} I^{p,q}$ such that $W_m H_{\mathbb{C}} = \bigoplus_{p+q \le m} I^{p,q}$, $F^p H_{\mathbb{C}} = \bigoplus_{r \ge p} I^{r,q}$, and $I^{p,q} \equiv \overline{I^{q,p}} \pmod{\bigoplus_{r < p,\, s < q} I^{r,s}}$.
2. **Strictness.** Every morphism $f : H \to H'$ of mixed Hodge structures is **strict** with respect to both $W_\bullet$ and $F^\bullet$: for all $m, p \in \mathbb{Z}$,

$$f(W_m H_{\mathbb{Q}}) = \operatorname{im}(f) \cap W'_m H'_{\mathbb{Q}}, \qquad f_{\mathbb{C}}(F^p H_{\mathbb{C}}) = \operatorname{im}(f_{\mathbb{C}}) \cap F'^p H'_{\mathbb{C}},$$

and in fact $f_{\mathbb{C}}(W_m H_{\mathbb{C}} \cap F^p H_{\mathbb{C}}) = \operatorname{im}(f_{\mathbb{C}}) \cap W'_m H'_{\mathbb{C}} \cap F'^p H'_{\mathbb{C}}$.
3. **Abelian category.** Endowing $\ker(f)$ with the induced filtrations and $\operatorname{coker}(f)$ with the quotient filtrations makes $\mathrm{MHS}_{\mathbb{Q}}$ an abelian category in which the functors $\mathrm{Gr}^W_m$, $\mathrm{Gr}_F^p$, and $\mathrm{Gr}_F^p \mathrm{Gr}^W_{p+q}$ are exact.

## Depends on

- [Mixed Hodge Structure](../../../Geometry/not-yet-classified/rational-hodge-structures/mixed-hodge-structure.md)
- [Mixed Hodge Map](../../../Geometry/not-yet-classified/rational-hodge-structures/mixed-hodge-map.md)
- [Gr](../../../LinearAlgebra/bases-and-dimension/filtered-vector-spaces/gr.md)

## Proof depends on

- [Mixed Hodge Structure](../../../Geometry/not-yet-classified/rational-hodge-structures/mixed-hodge-structure.md)
- [Mixed Hodge Map](../../../Geometry/not-yet-classified/rational-hodge-structures/mixed-hodge-map.md)
- [Gr](../../../LinearAlgebra/bases-and-dimension/filtered-vector-spaces/gr.md)

## Sources

- P. Deligne, *Théorie de Hodge, II*, [Publ. Math. IHÉS 40 (1971), 5–57](https://doi.org/10.1007/BF02684692), §1.2 and §2.3, Lemma 1.2.8 and Theorem 2.3.5.
- C. A. M. Peters and J. H. M. Steenbrink, [*Mixed Hodge Structures*](https://doi.org/10.1007/978-3-540-77017-6), Ergebnisse der Mathematik 52, Springer, 2008, §3.1, Theorem 3.4 and Lemma 3.6.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §8.3.1, Theorem 8.21.
