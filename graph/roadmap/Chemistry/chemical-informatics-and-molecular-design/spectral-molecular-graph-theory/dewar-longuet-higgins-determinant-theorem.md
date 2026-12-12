# Dewar–Longuet-Higgins determinant and algebraic structure count theorem

For a bipartite molecular graph the adjacency determinant is $(-1)^{n/2}$ times the square of the algebraic structure count; for benzenoids and other plane bipartite graphs with all inner faces of length $4j+2$ it is $\pm$ the squared number of Kekulé structures.

Let $G$ be a finite simple bipartite graph with $n\ge1$ vertices, parts $V_+$, $V_-$ and adjacency matrix $A$. If $|V_+|\ne|V_-|$ then $\det A=0$ and $G$ has no perfect matching. Suppose $|V_+|=|V_-|=n/2$ and fix labelings $V_+=\{u_1,\dots,u_{n/2}\}$, $V_-=\{w_1,\dots,w_{n/2}\}$. Each perfect matching (Kekulé structure) $M$ determines a permutation $\sigma_M$ with $M=\{u_iw_{\sigma_M(i)}\}$; let $K_\pm$ be the numbers of perfect matchings with $\operatorname{sgn}\sigma_M=\pm1$, $K=K_++K_-$ and $\mathrm{ASC}(G)=|K_+-K_-|$ (independent of the labelings). Then

$$\det A=(-1)^{n/2}\,\mathrm{ASC}(G)^2.$$

If moreover $G$ is embedded in the plane so that every bounded face is bounded by a cycle of length $\equiv2\pmod4$ (for example a benzenoid system, all of whose bounded faces are hexagons), then all perfect matchings have the same sign, $\mathrm{ASC}(G)=K$ and

$$\det A=(-1)^{n/2}K^2.$$

In that case $A$ is nonsingular iff $G$ has a Kekulé structure.

## Context

Graduate quantum chemistry. Dewar and Longuet-Higgins tied the resonance (Kekulé-structure) picture to molecular-orbital theory: the product of the Hückel orbital energies relative to $\alpha$ is controlled by the number of Kekulé structures. For plane bipartite graphs with faces of length $4j$, such as those containing four-membered rings, structures can cancel and $\mathrm{ASC}<K$.

## Depends on

None.

## Proof depends on

None.

## Expansion

With $A=\begin{pmatrix}0&B\\B^{\mathsf T}&0\end{pmatrix}$ and $B$ of size $n/2$, $\det A=(-1)^{n/2}(\det B)^2$ (swap the two block columns), and $\det B=\sum_\sigma\operatorname{sgn}\sigma\prod_iB_{i\sigma(i)}=K_+-K_-$ since the nonzero terms are exactly the perfect matchings. For the plane case: the symmetric difference of two perfect matchings $M,M'$ is a disjoint union of $M$-alternating cycles, and $\sigma_{M'}\sigma_M^{-1}$ has a cycle of length $\ell$ for each alternating cycle of length $2\ell$, so the signs agree iff each such cycle has length $\equiv2\pmod4$. By Euler's formula applied to a cycle $C$ and its interior, if every bounded face has length $\equiv2\pmod4$ then $|C|\equiv2+2i\pmod4$, where $i$ is the number of vertices strictly inside $C$; for an alternating cycle the interior vertices are matched among themselves (planarity), so $i$ is even and $|C|\equiv2\pmod4$. Lean ingredients: block determinants, the permutation expansion, symmetric differences of matchings, and Euler's formula for plane graphs.

## Sources

- Michael James Stewart Dewar and Hugh Christopher Longuet-Higgins, *The correspondence between the resonance and molecular orbital theories*, Proceedings of the Royal Society of London. Series A. Mathematical and Physical Sciences 214(1119) (1952) 482–493. <https://doi.org/10.1098/rspa.1952.0184>
- Ivan Gutman and Oskar E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986. <https://doi.org/10.1007/978-3-642-70982-1>
