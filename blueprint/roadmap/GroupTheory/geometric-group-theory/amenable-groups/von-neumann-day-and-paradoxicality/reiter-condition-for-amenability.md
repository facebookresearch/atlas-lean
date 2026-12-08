# Reiter's condition P_p characterizing amenability

For any $1 \le p < \infty$, a discrete group $G$ admits a left-invariant mean if and only if for every finite subset $F \subseteq G$ and $\varepsilon > 0$ there is a nonnegative $f \in \ell^p(G)$ with $\|f\|_p = 1$ and $\|g \cdot f - f\|_p < \varepsilon$ for all $g \in F$.

**Theorem (Reiter, 1965).** Let $G$ be a discrete group and let $1 \le p < \infty$. Then $G$ admits a left-invariant mean if and only if $G$ satisfies **Reiter's condition $(P_p)$**: for every finite subset $F \subseteq G$ and every $\varepsilon > 0$, there exists a finitely supported nonnegative function $f \in \ell^p(G)$ with $\|f\|_p = 1$ such that

$$
\|g \cdot f - f\|_p < \varepsilon \qquad \text{for all } g \in F,
$$

where $(g \cdot f)(x) = f(g^{-1}x)$.

**Proof outline.** Given condition $(P_1)$, any weak-$*$ cluster point in $\ell^\infty(G, \mathbb{R})'$ of the net of probability densities $f \in \ell^1(G)$ (viewing $\ell^1(G) \hookrightarrow \ell^\infty(G)'$) is a left-invariant mean on $G$ by Banach–Alaoglu. Conversely, given a left-invariant mean $m$ and a finite subset $F \subseteq G$, weak-$*$ density of finitely supported probability densities yields a net $(f_\alpha)$ of nonnegative unit vectors in $\ell^1(G)$ such that the tuple $(g \cdot f_\alpha - f_\alpha)_{g \in F}$ converges weakly to $0$ in the product Banach space $\bigoplus_{g \in F} \ell^1(G)$. By Mazur's lemma (Hahn–Banach separation for convex sets), $0$ lies in the norm closure of the convex hull of $\{(g \cdot f_\alpha - f_\alpha)_{g \in F}\}$, producing a single convex combination $f$ with $\|g \cdot f - f\|_1 < \varepsilon$ for all $g \in F$ simultaneously, establishing $(P_1)$. Equivalence between $(P_1)$ and $(P_p)$ for $1 < p < \infty$ follows from the Mazur-map inequalities $|a^p - b^p| \ge |a - b|^p$ and $|a^p - b^p| \le p |a - b|(a^{p-1} + b^{p-1})$ for $a, b \ge 0$ combined with Hölder's inequality.

## Depends on

- [Left-invariant mean on a group](../left-invariant-mean.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

## Proof depends on

- [Left-invariant mean on a group](../left-invariant-mean.md)
- [Banach–Alaoglu–Bourbaki theorem](../../../../Analysis/banach-spaces/duality-and-weak-topologies/banach-alaoglu-theorem/banach-alaoglu-bourbaki.md)
- [Hahn–Banach extension of a linear functional dominated by a sublinear functional](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-real-sublinear.md)

## Sources

- Hans Reiter, *On some properties of locally compact groups*, Indag. Math. (Proc. Kon. Ned. Akad. Wet.) 27 (1965), 697–701, [DOI 10.1016/S1385-7258(65)50071-8](https://doi.org/10.1016/S1385-7258(65)50071-8).
- Alan L. T. Paterson, *Amenability*, Mathematical Surveys and Monographs, vol. 29, American Mathematical Society (1988), [DOI 10.1090/surv/029](https://doi.org/10.1090/surv/029), Chapter 0 and Chapter 4.
- Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)*, New Mathematical Monographs, vol. 11, Cambridge University Press (2008), Appendix G, Theorem G.3.2, [DOI 10.1017/CBO9780511542749](https://doi.org/10.1017/CBO9780511542749).
