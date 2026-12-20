# Logarithmic de Rham complex and Poincaré residue

For a smooth compactification $\bar X$ of $U = \bar X \setminus D$ with simple normal crossing boundary divisor $D = \bigcup_i D_i$, the logarithmic de Rham complex $\Omega^\bullet_{\bar X}(\log D)$ computes $H^*(U, \mathbb{C})$ and its pole-order weight-graded pieces are identified via Poincaré residues with de Rham complexes of intersections $D_I$.

Let $\bar X$ be a smooth complex manifold of complex dimension $n \ge 0$, let $D = \bigcup_{i=1}^N D_i \subset \bar X$ be a reduced simple normal crossing divisor with smooth irreducible components $D_i$, and let $j : U = \bar X \setminus D \hookrightarrow \bar X$ be the open inclusion.

1. **Logarithmic de Rham complex.** The sheaf $\Omega^p_{\bar X}(\log D) \subseteq j_* \Omega^p_U$ of **meromorphic $p$-forms with logarithmic poles along $D$** consists of local meromorphic $p$-forms $\alpha$ on $\bar X$ such that both $\alpha$ and $d\alpha$ have at most simple poles along $D$. In local holomorphic coordinates $(z_1, \dots, z_n)$ where $D = \{z_1 \cdots z_r = 0\}$ ($0 \le r \le n$), $\Omega^1_{\bar X}(\log D)$ is freely generated over $\mathcal{O}_{\bar X}$ by $\frac{dz_1}{z_1}, \dots, \frac{dz_r}{z_r}, dz_{r+1}, \dots, dz_n$, and $\Omega^p_{\bar X}(\log D) = \bigwedge^p_{\mathcal{O}_{\bar X}} \Omega^1_{\bar X}(\log D)$.
2. **Comparison with open cohomology.** The inclusion $\Omega^\bullet_{\bar X}(\log D) \hookrightarrow j_* \Omega^\bullet_U$ is a quasi-isomorphism, giving $\mathbb{H}^k(\bar X, \Omega^\bullet_{\bar X}(\log D)) \cong H^k(U, \mathbb{C})$.
3. **Weight filtration and Poincaré residue.** Filter $\Omega^p_{\bar X}(\log D)$ by pole order: $W_m \Omega^p_{\bar X}(\log D) = \Omega^m_{\bar X}(\log D) \wedge \Omega^{p-m}_{\bar X}$ for $0 \le m \le p$ ($W_m = 0$ for $m < 0$, $W_m = \Omega^p_{\bar X}(\log D)$ for $m \ge p$). For each ordered subset $I = \{i_1 < \cdots < i_m\} \subseteq \{1, \dots, N\}$, set $D_I = \bigcap_{i \in I} D_i$ with inclusion $a_I : D_I \hookrightarrow \bar X$ (and $D^{(m)} = \bigsqcup_{|I|=m} D_I$ with $a_m : D^{(m)} \to \bar X$). Iterated Poincaré residue along $D_{i_1}, \dots, D_{i_m}$ yields an isomorphism of complexes

$$\operatorname{Res}_m : \mathrm{Gr}^W_m \Omega^\bullet_{\bar X}(\log D) \xrightarrow{\;\sim\;} (a_m)_* \Omega^\bullet_{D^{(m)}}[-m],$$

identifying $\mathrm{Gr}^W_m \Omega^p_{\bar X}(\log D)$ with $(a_m)_* \Omega^{p-m}_{D^{(m)}}$ in each degree $p \ge m$. (The same logarithmic de Rham complex also supplies the logarithmic differentials in the expansion of [Logarithmic de Rham complexes and $E_1$-degeneration](../../birational-geometry/vanishing-theorems-and-multiplier-ideals/logarithmic-de-rham-complexes-and-e1-degeneration.md).)

## Depends on

- [Dolbeault complex and cohomology](../kahler-hodge-theory/dolbeault-complex-and-cohomology.md)
- [Simple normal crossing divisor](../../birational-geometry/simple-normal-crossing-divisor.md)

## Proof depends on

- [Dolbeault complex and cohomology](../kahler-hodge-theory/dolbeault-complex-and-cohomology.md)
- [Simple normal crossing divisor](../../birational-geometry/simple-normal-crossing-divisor.md)

## Sources

- P. Deligne, *Théorie de Hodge, II*, [Publ. Math. IHÉS 40 (1971), 5–57](https://doi.org/10.1007/BF02684692), §3.1, Proposition 3.1.5 and Proposition 3.1.8.
- C. A. M. Peters and J. H. M. Steenbrink, [*Mixed Hodge Structures*](https://doi.org/10.1007/978-3-540-77017-6), Ergebnisse der Mathematik 52, Springer, 2008, §4.1, Lemma 4.2 and Proposition 4.3.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §8.2.2, Proposition 8.15.
