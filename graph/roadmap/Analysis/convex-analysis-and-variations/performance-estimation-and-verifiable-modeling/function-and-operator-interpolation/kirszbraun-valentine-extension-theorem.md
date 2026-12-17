# Kirszbraun–Valentine extension theorem

Every $L$-Lipschitz map $T \colon S \to H$ defined on an arbitrary nonempty subset $S$ of a real Hilbert space $H$ (with $L \ge 0$) extends to an $L$-Lipschitz map $\widetilde{T} \colon H \to H$ with the same Lipschitz constant $L$.

Let $H$ be a real Hilbert space, let $S \subseteq H$ be nonempty, let $L \ge 0$, and let $T \colon S \to H$ satisfy $\|Tx - Ty\| \le L\|x - y\|$ for all $x, y \in S$. Then there exists a map $\widetilde{T} \colon H \to H$ such that $\widetilde{T}(x) = T(x)$ for all $x \in S$ and

$$
\|\widetilde{T}(x) - \widetilde{T}(y)\| \le L\|x - y\| \qquad \forall x, y \in H.
$$

For $L = 0$ any constant extension works; for $L > 0$, rescaling by $1/L$ reduces to nonexpansive maps ($L = 1$). The key finite-intersection step (Kirszbraun's lemma) shows that if $\|y_i - y_j\| \le \|x_i - x_j\|$ for $1 \le i, j \le m$ and $x_0 \in H$, then the closed balls $\overline{B}(y_i, \|x_i - x_0\|)$ have nonempty intersection: minimizing the continuous convex function $y \mapsto \max_i (\|y - y_i\|^2 - \|x_0 - x_i\|^2)$ over the compact convex hull of $\{y_1, \dots, y_m\}$ yields a point $y_0$ satisfying $\|y_0 - y_i\| \le \|x_0 - x_i\|$ for all $i$ via the inner-product polarization identity and convex optimality. Weak compactness extends one point at a time to arbitrary $S$, and Zorn's lemma completes the extension to all of $H$.

## Expansion

Statement prerequisites:

- [Nonexpansive self-map](../../../fixed-point-theory/browder-g-hde-kirk-fixed-point-theorem/is-nonexpansive-self-map.md)

Proof prerequisites:

- [Nonexpansive self-map](../../../fixed-point-theory/browder-g-hde-kirk-fixed-point-theorem/is-nonexpansive-self-map.md)
- [Convex hull of a compact set is compact](../../../../Geometry/convex-geometry/exposed-and-extreme-faces/straszewicz-s-theorem/convex-hull-of-compact.md)

## Sources

- M. D. Kirszbraun, "Über die zusammenziehende und Lipschitzsche Transformationen," *Fundamenta Mathematicae* 22:77–108, 1934, [doi:10.4064/fm-22-1-77-108](https://doi.org/10.4064/fm-22-1-77-108).
- F. A. Valentine, "A Lipschitz condition preserving extension for a vector function," *American Journal of Mathematics* 67(1):83–93, 1945, Theorem 1, [doi:10.2307/2371917](https://doi.org/10.2307/2371917).
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Springer, 2017, Theorem 21.12, [doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5).
