# Kontsevich's combinatorial ribbon-graph formula for $\psi$-class intersections

Kontsevich's main combinatorial identity equates the Laplace transform of the top-degree $\psi$-class intersection numbers on $\overline{\mathcal{M}}_{g,n}$ with an explicit finite sum over trivalent ribbon graphs weighted by reciprocal sums of face parameters.

For $2g - 2 + n > 0$, let $\mathcal{G}_{g,n}^{(3)}$ denote the finite set of isomorphism classes of trivalent ribbon graphs of genus $g$ with $n$ labeled boundary faces, and let $\lambda_1, \dots, \lambda_n$ be positive real variables (with $\operatorname{Re}(\lambda_i) > 0$). For each edge $e \in E(\Gamma)$, write $i(e), j(e) \in \{1, \dots, n\}$ for the labels of the two boundary faces incident to the two sides of $e$ (possibly $i(e) = j(e)$). Then Kontsevich's Main Identity states:

$$\sum_{\substack{d_1, \dots, d_n \ge 0 \\ \sum d_i = 3g - 3 + n}} \langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g \prod_{i=1}^n \frac{(2d_i - 1)!!}{\lambda_i^{2d_i + 1}} = 2^{2g - 2 + n} \sum_{\Gamma \in \mathcal{G}_{g,n}^{(3)}} \frac{1}{|\operatorname{Aut}(\Gamma)|} \prod_{e \in E(\Gamma)} \frac{1}{\lambda_{i(e)} + \lambda_{j(e)}},$$

where $(-1)!! := 1$ and $(2d - 1)!! = 1 \cdot 3 \cdots (2d - 1)$ for $d \ge 1$.

For example, at $(g, n) = (0, 3)$, the four trivalent ribbon graphs with $3$ labeled faces and $3$ edges ($1$ theta graph and $3$ dumbbell graphs, each with $|\operatorname{Aut}| = 1$) yield $2\bigl(\frac{1}{(\lambda_1+\lambda_2)(\lambda_2+\lambda_3)(\lambda_1+\lambda_3)} + \sum_{\mathrm{cyc}} \frac{1}{2\lambda_1(\lambda_1+\lambda_2)(\lambda_1+\lambda_3)}\bigr) = \frac{1}{\lambda_1 \lambda_2 \lambda_3}$, recovering $\langle \tau_0^3 \rangle_0 = 1$; at $(g, n) = (1, 1)$, the unique trivalent ribbon graph with $1$ face and $3$ edges (the genus-$1$ theta graph, $|\operatorname{Aut}| = 6$) gives $2 \cdot \frac{1}{6} \cdot \frac{1}{(2\lambda_1)^3} = \frac{1}{24 \lambda_1^3}$, matching $\langle \tau_1 \rangle_1 \cdot 1!! \cdot \lambda_1^{-3} = \frac{1}{24 \lambda_1^3}$.

## Proof

This follows Looijenga's exposé (§§2–3, pp. 194–198); two steps are still to be broken down (see Expansion).

- By [Kontsevich's piecewise-linear representatives of the first Chern classes](kontsevich-combinatorial-psi-class-formula-proof/kontsevich-piecewise-linear-chern-forms.md), the forms $\omega_i$ on the combinatorial moduli space represent the first Chern classes of the line bundles $\mathcal{L}_i$. On each nonempty fixed-perimeter fibre of an odd-valent cell (all vertices of the ribbon graph have odd degree), the $2$-form $\Omega = \sum_i p_i^2 \omega_i$ restricts to a nondegenerate symplectic form with constant coefficients, which orients the cells (Looijenga, p. 194). $\Omega$ is closed relative to the perimeter map, and its pull-back along the Strebel homeomorphism represents $\sum_i p_i^2 \psi_i$ (p. 197).
- Integrating $\Omega^d/d!$ over the fibres of the perimeter map, restricted to the cycle of ribbon graphs with prescribed odd vertex degrees, therefore gives a polynomial in the perimeters whose coefficient at $\prod_i p_i^{2d_i}$ is that cycle's correlator $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_{\mathbf{m},g}$ divided by $\prod_i d_i!$. A Laplace transform in the perimeters, $\int_{\mathbb{R}_{>0}^n} dp_1 \cdots dp_n \, e^{-\sum_i \lambda_i p_i}$, turns this polynomial into $2^d$ times the sum of the correlators with the factors $\prod_i (2d_i - 1)!!\,\lambda_i^{-(2d_i+1)}$, since $(2d_i)!/d_i! = 2^{d_i}(2d_i-1)!!$ (Looijenga (3)–(4), p. 197).
- On the other side, the Laplace transform is a sum of one contribution per open cell. On a cell, $dp_1 \wedge \cdots \wedge dp_n \wedge \Omega^d/d!$ is a constant times the measure given by the edge lengths, and the constant is the first Expansion item below. With $\lambda_s$ the mean of $\lambda_i$ and $\lambda_{i'}$ for the two boundary cycles $i, i'$ along an edge $s$, one has $\sum_i \lambda_i p_i = 2 \sum_s \lambda_s l_s$. So each cell contributes $|\operatorname{Aut}(\Gamma)|^{-1}$ times a power of $2$ times $\prod_s \lambda_s^{-1}$ (p. 198).
- Looijenga's counts $2d = |\Gamma_1| - n$ and $2 - 2g = |\Gamma_0| - |\Gamma_1| + n$ then give his identity (5) (p. 198), which equates the two sides for these cycles. His generating function for the correlators reduces to Witten's when only trivalent vertices are allowed, with the plus sign (p. 196).

## Depends on

- [Descendant $\psi$-class intersection numbers $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g$](descendant-intersection-numbers.md)
- [Metric ribbon graphs and the Strebel–Harer–Penner–Kontsevich orbicell decomposition](metric-ribbon-graphs-and-orbicell-decomposition.md)

## Proof depends on

- [Descendant $\psi$-class intersection numbers $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g$](descendant-intersection-numbers.md)
- [Metric ribbon graphs and the Strebel–Harer–Penner–Kontsevich orbicell decomposition](metric-ribbon-graphs-and-orbicell-decomposition.md)
- [Kontsevich's piecewise-linear representatives of the first Chern classes](kontsevich-combinatorial-psi-class-formula-proof/kontsevich-piecewise-linear-chern-forms.md)
- [Witten's free energy $F(t_0, t_1, \dots)$ and partition function $Z_{\mathrm{WK}}$](witten-free-energy-and-tau-function.md)

## Expansion

This node is still to be broken down. A good expansion states and links:

- the volume of Kontsevich's $2$-form on each open cell, $dp_1 \wedge \cdots \wedge dp_n \wedge \Omega^d/d!$ as a constant times the edge-length measure (Looijenga, p. 197, where the first $n$ coordinates are left unnamed); on a trivalent cell the constant is $2^{5g-5+2n}$ for $\Omega = \sum_i p_i^2 \omega_i$;
- the trivalent specialisation of Looijenga's identity (5) (with $\mathbf{m}$ concentrated in degree $1$) and its rewriting to the stated form.

## Remarks

The expansion sketch this page carried before, following Kontsevich's paper:

- Kontsevich's piecewise-linear representative $c_1(\mathbb{L}_i) = \sum_{k < l} d(p_{i,k}/L_i) \wedge d(p_{i,l}/L_i)$ of the first Chern class of the circle bundle $S^1_i$ on $\operatorname{RG}^{\mathrm{met}}_{g,n}$ (Kontsevich 1992, §2.2; Arbarello–Cornalba 1996, §3);
- verification that Kontsevich's combinatorial $2$-form $\Omega(L) = \frac{1}{2} \sum_{i=1}^n L_i^2 \omega_i$ gives $dL_1 \wedge \cdots \wedge dL_n \wedge \Omega(L)^{d}/d!$, $d = 3g-3+n$, equal to $2^{2g-2+n}$ times the Lebesgue measure $\prod_e d\ell_e$ on each top-dimensional trivalent cell; without the factor $\frac{1}{2}$ the constant is $2^d$ times as large, $2^{5g-5+2n}$ (Kontsevich 1992, Lemma 3.1 and §3.2);
- integration of $\exp(-\sum_{i=1}^n \lambda_i L_i) \, dL_1 \wedge \cdots \wedge dL_n \wedge \Omega(L)^{3g-3+n} / (3g-3+n)!$ over $\mathbb{R}_{>0}^n \times \mathcal{M}_{g,n}$ using the Laplace transform $\int_0^\infty L^{2d} e^{-\lambda L} dL = (2d)! / \lambda^{2d+1}$ and $\int_0^\infty e^{-(\lambda_{i(e)}+\lambda_{j(e)})\ell_e} d\ell_e = (\lambda_{i(e)}+\lambda_{j(e)})^{-1}$ (Kontsevich 1992, Main Identity, p. 11).

## Sources

- M. Kontsevich, *Intersection theory on the moduli space of curves and the matrix Airy function*, Comm. Math. Phys. 147 (1992), §3, Main Identity, pp. 10–15, [https://doi.org/10.1007/BF02099526](https://doi.org/10.1007/BF02099526).
- E. Looijenga, *Intersection theory on Deligne–Mumford compactifications (after Witten and Kontsevich)*, Séminaire Bourbaki, Exp. 768, Astérisque 216 (1993), §3, pp. 199–206, [https://www.numdam.org/item/SB_1992-1993__35__187_0/](https://www.numdam.org/item/SB_1992-1993__35__187_0/).
- E. Arbarello and M. Cornalba, *Combinatorial and algebro-geometric cohomology classes on the moduli spaces of curves*, J. Algebraic Geom. 5 (1996), §3, Theorem 3.1, pp. 720–733.
