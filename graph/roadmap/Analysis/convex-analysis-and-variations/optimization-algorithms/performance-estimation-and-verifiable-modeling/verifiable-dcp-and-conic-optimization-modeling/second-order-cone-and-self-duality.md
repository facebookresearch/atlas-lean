# Second-order cone, rotated Lorentz cone, and self-duality

The second-order (Lorentz) cone $\mathcal{Q}^{n+1} = \{(x, t) \in \mathbb{R}^n \times \mathbb{R} : \|x\|_2 \le t\}$ is a proper, self-dual convex cone in $\mathbb{R}^{n+1}$, and the rotated second-order cone $\mathcal{Q}_r^{n+2} = \{(x, y, z) : \|x\|_2^2 \le 2yz,\, y, z \ge 0\}$ is orthogonally isomorphic to $\mathcal{Q}^{n+2}$.

Let $n \ge 1$. Define the **second-order (Lorentz) cone** $\mathcal{Q}^{n+1} \subseteq \mathbb{R}^n \times \mathbb{R}$ and the **rotated second-order cone** $\mathcal{Q}_r^{n+2} \subseteq \mathbb{R}^n \times \mathbb{R} \times \mathbb{R}$ by

$$
\mathcal{Q}^{n+1} := \bigl\{(x, t) \in \mathbb{R}^n \times \mathbb{R} : \|x\|_2 \le t\bigr\}, \qquad \mathcal{Q}_r^{n+2} := \bigl\{(x, y, z) \in \mathbb{R}^n \times \mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0} : \|x\|_2^2 \le 2 y z\bigr\}.
$$

Then:

1. **Proper cone:** $\mathcal{Q}^{n+1}$ is closed, convex (as the epigraph of $\|\cdot\|_2$), pointed ($\mathcal{Q}^{n+1} \cap (-\mathcal{Q}^{n+1}) = \{0\}$), and has nonempty interior $\operatorname{int}(\mathcal{Q}^{n+1}) = \{(x, t) : \|x\|_2 < t\}$.
2. **Self-duality:** Under the standard Euclidean inner product on $\mathbb{R}^n \times \mathbb{R}$, the dual cone $(\mathcal{Q}^{n+1})^* := \{(u, s) : \langle u, x \rangle + s t \ge 0\;\; \forall (x, t) \in \mathcal{Q}^{n+1}\}$ satisfies $(\mathcal{Q}^{n+1})^* = \mathcal{Q}^{n+1}$. Proof: by Cauchy–Schwarz, $\inf_{\|x\|_2 \le t} (\langle u, x \rangle + s t) = t(s - \|u\|_2)$ for $t \ge 0$, which is nonnegative for all $t \ge 0$ iff $\|u\|_2 \le s$.
3. **Orthogonal equivalence with $\mathcal{Q}_r^{n+2}$:** The orthogonal linear map $(x, y, z) \mapsto \bigl(x,\, \frac{y - z}{\sqrt{2}},\, \frac{y + z}{\sqrt{2}}\bigr)$ maps $\mathcal{Q}_r^{n+2}$ bijectively onto $\mathcal{Q}^{n+2}$, because $\|x\|_2^2 + \frac{(y - z)^2}{2} \le \frac{(y + z)^2}{2} \iff \|x\|_2^2 \le 2yz$ and $y + z \ge \sqrt{2}\|x\|_2$ with $y, z \ge 0$ matches $y + z \ge 0$ and $yz \ge 0$. Hence $\mathcal{Q}_r^{n+2}$ is also a proper self-dual cone.

## Depends on

- [Epigraph reformulation equivalence and convexity characterization](epigraph-reformulation-equivalence.md)
- [Weak duality and strong duality for conic programs](../../../optimality-conditions-duality-and-subdifferentials/lagrange-duality/conic-duality.md)

## Proof depends on

- [Epigraph reformulation equivalence and convexity characterization](epigraph-reformulation-equivalence.md)

## Sources

- F. Alizadeh and D. Goldfarb, "Second-order cone programming," *Mathematical Programming* 95(1):3–51, 2003, Section 2, [doi:10.1007/s10107-002-0339-5](https://doi.org/10.1007/s10107-002-0339-5).
- M. S. Lobo, L. Vandenberghe, S. Boyd, and H. Lebret, "Applications of second-order cone programming," *Linear Algebra and its Applications* 284(1–3):193–228, 1998, Section 2, [doi:10.1016/S0024-3795(98)10032-0](https://doi.org/10.1016/S0024-3795(98)10032-0).
