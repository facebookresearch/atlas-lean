# Kontsevich's combinatorial ribbon-graph formula for $\psi$-class intersections

Kontsevich's main combinatorial identity equates the Laplace transform of the top-degree $\psi$-class intersection numbers on $\overline{\mathcal{M}}_{g,n}$ with an explicit finite sum over trivalent ribbon graphs weighted by reciprocal sums of face parameters.

For $2g - 2 + n > 0$, let $\mathcal{G}_{g,n}^{(3)}$ denote the finite set of isomorphism classes of trivalent ribbon graphs of genus $g$ with $n$ labeled boundary faces, and let $\lambda_1, \dots, \lambda_n$ be positive real variables (with $\operatorname{Re}(\lambda_i) > 0$). For each edge $e \in E(\Gamma)$, write $i(e), j(e) \in \{1, \dots, n\}$ for the labels of the two boundary faces incident to the two sides of $e$ (possibly $i(e) = j(e)$). Then Kontsevich's Main Identity states:

$$\sum_{\substack{d_1, \dots, d_n \ge 0 \\ \sum d_i = 3g - 3 + n}} \langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g \prod_{i=1}^n \frac{(2d_i - 1)!!}{\lambda_i^{2d_i + 1}} = 2^{2g - 2 + n} \sum_{\Gamma \in \mathcal{G}_{g,n}^{(3)}} \frac{1}{|\operatorname{Aut}(\Gamma)|} \prod_{e \in E(\Gamma)} \frac{1}{\lambda_{i(e)} + \lambda_{j(e)}},$$

where $(-1)!! := 1$ and $(2d - 1)!! = 1 \cdot 3 \cdots (2d - 1)$ for $d \ge 1$.

For example, at $(g, n) = (0, 3)$, the four trivalent ribbon graphs with $3$ labeled faces and $3$ edges ($1$ theta graph and $3$ dumbbell graphs, each with $|\operatorname{Aut}| = 1$) yield $2\bigl(\frac{1}{(\lambda_1+\lambda_2)(\lambda_2+\lambda_3)(\lambda_1+\lambda_3)} + \sum_{\mathrm{cyc}} \frac{1}{2\lambda_1(\lambda_1+\lambda_2)(\lambda_1+\lambda_3)}\bigr) = \frac{1}{\lambda_1 \lambda_2 \lambda_3}$, recovering $\langle \tau_0^3 \rangle_0 = 1$; at $(g, n) = (1, 1)$, the unique trivalent ribbon graph with $1$ face and $3$ edges (the genus-$1$ theta graph, $|\operatorname{Aut}| = 6$) gives $2 \cdot \frac{1}{6} \cdot \frac{1}{(2\lambda_1)^3} = \frac{1}{24 \lambda_1^3}$, matching $\langle \tau_1 \rangle_1 \cdot 1!! \cdot \lambda_1^{-3} = \frac{1}{24 \lambda_1^3}$.

## Depends on

- [Descendant $\psi$-class intersection numbers $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g$](descendant-intersection-numbers.md)
- [Metric ribbon graphs and the Strebel–Harer–Penner–Kontsevich orbicell decomposition](metric-ribbon-graphs-and-orbicell-decomposition.md)

## Proof depends on

- [Descendant $\psi$-class intersection numbers $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g$](descendant-intersection-numbers.md)
- [Metric ribbon graphs and the Strebel–Harer–Penner–Kontsevich orbicell decomposition](metric-ribbon-graphs-and-orbicell-decomposition.md)

## Expansion

This node is still to be expanded into modular steps:

- Kontsevich's piecewise-linear representative $c_1(\mathbb{L}_i) = \sum_{k < l} d(p_{i,k}/L_i) \wedge d(p_{i,l}/L_i)$ of the first Chern class of the circle bundle $S^1_i$ on $\operatorname{RG}^{\mathrm{met}}_{g,n}$ (Kontsevich 1992, §2.2; Arbarello–Cornalba 1996, §3);
- verification that Kontsevich's combinatorial $2$-form $\Omega(L) = \frac{1}{2} \sum_{i=1}^n L_i^2 \omega_i$ has volume form equal to $2^{5g-5+2n}$ times the Lebesgue measure $\prod_e d\ell_e$ on each top-dimensional trivalent cell (Kontsevich 1992, Lemma 3.1 and §3.2);
- integration of $\exp(-\sum_{i=1}^n \lambda_i L_i) \, \Omega(L)^{3g-3+n} / (3g-3+n)!$ over $\mathbb{R}_{>0}^n \times \mathcal{M}_{g,n}$ using the Laplace transform $\int_0^\infty L^{2d} e^{-\lambda L} dL = (2d)! / \lambda^{2d+1}$ and $\int_0^\infty e^{-(\lambda_{i(e)}+\lambda_{j(e)})\ell_e} d\ell_e = (\lambda_{i(e)}+\lambda_{j(e)})^{-1}$ (Kontsevich 1992, Main Identity, p. 11).

## Sources

- M. Kontsevich, *Intersection theory on the moduli space of curves and the matrix Airy function*, Comm. Math. Phys. 147 (1992), §3, Main Identity, pp. 10–15, [https://doi.org/10.1007/BF02099526](https://doi.org/10.1007/BF02099526).
- E. Looijenga, *Intersection theory on Deligne–Mumford compactifications (after Witten and Kontsevich)*, Séminaire Bourbaki, Exp. 768, Astérisque 216 (1993), §3, pp. 199–206, [https://www.numdam.org/item/SB_1992-1993__35__187_0/](https://www.numdam.org/item/SB_1992-1993__35__187_0/).
- E. Arbarello and M. Cornalba, *Combinatorial and algebro-geometric cohomology classes on the moduli spaces of curves*, J. Algebraic Geom. 5 (1996), §3, Theorem 3.1, pp. 720–733.
