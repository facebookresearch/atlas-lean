# Identification of factors and loadings under the normalizations

In the [interactive fixed effects model](interactive-fixed-effects-model.md), let $F, F^*$ be $T \times r$ and $\Lambda, \Lambda^*$ be $N \times r$ matrices with $F\Lambda' = F^*\Lambda^{*\prime}$, $F'F/T = F^{*\prime}F^*/T = I_r$, and $\Lambda$ and $\Lambda^*$ of full column rank $r$. Suppose $\Lambda'\Lambda$ and $\Lambda^{*\prime}\Lambda^*$ are diagonal with distinct diagonal entries, each listed in decreasing order.

**Theorem.** $F^* = FS$ and $\Lambda^* = \Lambda S$ for a diagonal matrix $S$ with diagonal entries in $\{-1, 1\}$.

**Proof.** Because $\Lambda$ has full column rank, $\Lambda'$ maps $\mathbb R^N$ onto $\mathbb R^r$, so the column space of $F\Lambda'$ is that of $F$; likewise it is that of $F^*$. Hence $F^* = FG$ for some $r \times r$ matrix $G$, namely $G = F'F^*/T$. Then $G'G = F^{*\prime}F^*/T = I_r$, so $G$ is orthogonal. From $F\Lambda' = FG\Lambda^{*\prime}$, multiplying on the left by $F'/T$ gives $\Lambda' = G\Lambda^{*\prime}$, that is, $\Lambda^* = \Lambda G$.

Put $D_1 = \Lambda'\Lambda$ and $D_2 = \Lambda^{*\prime}\Lambda^* = G'D_1G$. Since $G$ is orthogonal, $D_1$ and $D_2$ have the same eigenvalues. As both are diagonal, these are their diagonal entries, and listing them in decreasing order gives $D_1 = D_2 = \mathrm{diag}(d_1, \dots, d_r)$. Now $D_1G = GD_2$ reads $(d_i - d_j)G_{ij} = 0$, and since the $d_i$ are distinct, $G_{ij} = 0$ for $i \ne j$. A diagonal orthogonal matrix has diagonal entries $\pm 1$, so $G = S$ as claimed.

The source states that restrictions (6) and (7) determine $\Lambda$ and $F$ given $F\Lambda'$, uniquely up to a columnwise sign change; this page states that conclusion under explicit conditions: full column rank of the loadings, distinct diagonal entries of $\Lambda'\Lambda$, and a fixed (decreasing) order of those entries.

## Depends on

- [Panel data models with interactive fixed effects](interactive-fixed-effects-model.md)

## Proof depends on

No page prerequisites beyond those under Depends on: the proof is linear algebra written out on the page.

## Sources

- J. Bai, "Panel data models with interactive fixed effects", *Econometrica* 77(4):1229–1279, 2009, <https://doi.org/10.3982/ECTA6135>: Section 3.1, restrictions (6)–(7) and footnotes 3–4.
