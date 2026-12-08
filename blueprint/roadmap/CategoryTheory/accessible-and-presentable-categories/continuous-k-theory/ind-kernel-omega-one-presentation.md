# Omega-one presentation of an Ind-kernel

Let $F:\mathcal A\to\mathcal B$ be an exact functor of small stable $\infty$-categories, and let $\mathcal K$ be the full subcategory of $\operatorname{Ind}(\mathcal A)$ on the objects sent to zero by $\operatorname{Ind}(F):\operatorname{Ind}(\mathcal A)\to\operatorname{Ind}(\mathcal B)$. Then $\mathcal K$ is $\omega_1$-compactly generated. Its $\omega_1$-compact objects are precisely the objects equivalent in $\operatorname{Ind}(\mathcal A)$ to a colimit

$$
\operatorname*{colim}\bigl(x_1\xrightarrow{f_1}x_2\xrightarrow{f_2}\cdots\bigr),\qquad x_n\in\mathcal A,\qquad F(f_n)=0\text{ in }\operatorname{Ho}(\mathcal B)\quad(n\ge 1).
$$

## Proof sketch

Efimov's Proposition 3.11 gives the generation assertion and the classification in this exact Ind-kernel setting. For the forward check on the displayed systems, $\operatorname{Ind}(F)$ preserves the sequential colimit; the telescope of the resulting zero maps is zero. The $x_n$ are compact in $\operatorname{Ind}(\mathcal A)$, so their countable colimit there is $\omega_1$-compact. The kernel is closed under colimits and is full, so this object is $\omega_1$-compact in the kernel as well. The classification in the other direction uses the kernel factorization argument, not just compactness of a countable colimit. Its triangulated telescope form is Krause's Theorem 7.4.1: factor maps from compact stages through compact stages with transition killed by the functor, then iterate and take the telescope.

## Depends on

- [Stable Infinity Category](../../../Topology/not-yet-classified/stable-infinity-category-models/stable-infinity-category.md)
- [Exact functors between stable ∞-categories](../../higher-categories/stable-infinity-categories/exact-functor-characterization.md)
- [Ind-completion of a small infinity-category](../infinity-categories/accessibility-and-ind-categories/ind-completion.md)
- [Kappa-compact object in an infinity-category](../infinity-categories/accessibility-and-ind-categories/kappa-compact-object.md)

## Proof depends on

- [Small colimits of compact objects](../infinity-categories/accessibility-and-ind-categories/compact-objects-small-colimits.md)

## Sources

- A. I. Efimov, *K-theory and localizing invariants of large categories*, Publications Mathématiques de l’IHÉS, online first (2026), DOI 10.5802/pmihes.32 — [source edition](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.32.pdf), Proposition 3.11 and formula (3.2), p. 26.
- H. Krause, *Localization theory for triangulated categories*, in *Triangulated Categories*, Cambridge University Press, 2010, pp. 161–235 — [author copy](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/krause2.pdf), Theorem 7.4.1, the triangulated factorization and telescope argument cited by Efimov.
