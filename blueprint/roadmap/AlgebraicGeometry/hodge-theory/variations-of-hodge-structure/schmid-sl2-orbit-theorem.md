# Schmid's $\mathrm{SL}_2$-orbit theorem and limiting mixed Hodge structure

Every horizontal nilpotent orbit $(N, F_\infty^\bullet)$ in a period domain $D$ is asymptotically modeled by a horizontal equivariant $\mathrm{SL}_2(\mathbb{R})$-orbit, and the pair $(W_\bullet(N), F_\infty^\bullet)$ forms a polarized limiting mixed Hodge structure on $H_{\mathbb{Q}}$.

Let $(N, F_\infty^\bullet)$ be a horizontal nilpotent orbit in a period domain $D = G_{\mathbb{R}}/V$ of weight $k$: that is, $N \in \mathfrak{g}_{\mathbb{Q}}$ is nilpotent, $N(F_\infty^p) \subseteq F_\infty^{p-1}$ for all $p$, and $\exp(zN) F_\infty^\bullet \in D$ for $\operatorname{Im}(z) \gg 0$.

**$\mathrm{SL}_2$-orbit theorem (Schmid 1973, Theorem 5.13 and Theorem 6.16).**

1. **Equivariant $\mathrm{SL}_2$-orbit.** There exists a homomorphism of real algebraic groups $\rho : \mathrm{SL}_2(\mathbb{R}) \to G_{\mathbb{R}}$ with $\rho_*\!\begin{pmatrix}0 & 1 \\ 0 & 0\end{pmatrix} = N$, a base point $o \in D$, and a horizontal holomorphic equivariant embedding $\tilde\rho : \mathbb{H} = \mathrm{SL}_2(\mathbb{R})/\mathrm{SO}(2) \to D$ with $\tilde\rho(i) = o$, together with a real-analytic function $g : (y_0, \infty) \to G_{\mathbb{R}}$ admitting a convergent Laurent expansion in $y^{-1}$ around $y = \infty$ with $g(\infty) = 1$, such that

$$\exp(iyN) F_\infty^\bullet = g(y)\, \tilde\rho(iy) \qquad (y > y_0),$$

and $\rho_* : \mathfrak{sl}_2(\mathbb{R}) \to \mathfrak{g}_{\mathbb{R}}$ is a morphism of real Hodge structures of type $(0,0)$ at the base points $i \in \mathbb{H}$ and $o = \tilde\rho(i) \in D$.
2. **Limiting mixed Hodge structure.** The monodromy weight filtration $W_\bullet(N)$ centered at $k$ and the limiting Hodge filtration $F_\infty^\bullet$ define a rational mixed Hodge structure $(H_{\mathbb{Q}}, W_\bullet(N), F_\infty^\bullet)$ such that $N : H_{\mathbb{Q}} \to H_{\mathbb{Q}}(-1)$ is a morphism of mixed Hodge structures and, for every $r \ge 0$, the bilinear form $Q_r(u, v) = Q(u, N^r v)$ polarizes the pure weight-$(k+r)$ Hodge structure on the primitive part $P_{k+r} = \ker(N^{r+1} : \mathrm{Gr}^W_{k+r} H_{\mathbb{Q}} \to \mathrm{Gr}^W_{k-r-2} H_{\mathbb{Q}})$.
3. **Asymptotic Hodge norm estimates.** For every nonzero $v \in W_m(N) \setminus W_{m-1}(N)$, the Hodge norm along the nilpotent orbit satisfies $\|v\|_{\exp(iyN) F_\infty^\bullet}^2 \asymp y^{m-k}$ as $y \to \infty$.

## Expansion

A full expansion should break this theorem into:

- Reduction of the horizontal differential equations for $\exp(iyN) F_\infty^\bullet$ to an algebraic system in $\mathfrak{g}_{\mathbb{R}}$ via the Cartan involution at $o$ (Schmid 1973, §5).
- Construction of the $\mathbb{R}$-split mixed Hodge structure $(W_\bullet(N), \hat F^\bullet)$ associated to $(W_\bullet(N), F_\infty^\bullet)$ and verification of the polarization relations on $\mathrm{Gr}^W_{k+r}$ (Deligne splitting; Cattani–Kaplan–Schmid 1986 for the several-variable $\mathrm{SL}_2$-orbit theorem).
- Derivation of the polynomial Hodge-norm asymptotics $\|v\|^2 \asymp y^{m-k}$ on $\mathrm{Gr}^W_m(N)$.

## Depends on

- [Schmid's nilpotent orbit theorem](schmid-nilpotent-orbit-theorem.md)
- [Monodromy theorem and monodromy weight filtration](monodromy-theorem-and-weight-filtration.md)
- [Mixed Hodge Structure](../../../Geometry/not-yet-classified/rational-hodge-structures/mixed-hodge-structure.md)

## Proof depends on

- [Schmid's nilpotent orbit theorem](schmid-nilpotent-orbit-theorem.md)
- [Monodromy theorem and monodromy weight filtration](monodromy-theorem-and-weight-filtration.md)
- [Mixed Hodge Structure](../../../Geometry/not-yet-classified/rational-hodge-structures/mixed-hodge-structure.md)

## Sources

- W. Schmid, *Variation of Hodge structure: the singularities of the period mapping*, [Invent. Math. 22 (1973), 211–319](https://doi.org/10.1007/BF01389674), §5–§6, Theorem 5.13 and Theorem 6.16.
- E. Cattani, A. Kaplan, and W. Schmid, *Degeneration of Hodge structures*, [Ann. of Math. 123 (1986), 457–535](https://doi.org/10.2307/1971333), §4, Theorem 4.20.
- J. Carlson, S. Müller-Stach, and C. Peters, [*Period Mappings and Period Domains*](https://doi.org/10.1017/9781316995846), 2nd ed., Cambridge University Press, 2017, §11.3, Theorem 11.3.1.
