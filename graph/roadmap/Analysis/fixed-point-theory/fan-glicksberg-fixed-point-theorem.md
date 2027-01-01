# Fan–Glicksberg fixed-point theorem

Let $K$ be a nonempty compact convex subset of a Hausdorff locally convex real topological vector space $E$, and let $\Phi$ assign to each $x\in K$ a set $\Phi(x)\subseteq K$ that is nonempty and convex. Suppose the graph $\lbrace (x,y)\in K\times K : y\in\Phi(x)\rbrace$ is closed in $E\times E$. Then $\Phi$ has a fixed point: some $x\in K$ with $x\in\Phi(x)$.

## Proof depends on

- [Kakutani fixed-point theorem](kakutani-fixed-point-theorem/exists-mem-self.md)

## Expansion

- For each closed convex symmetric neighborhood $V$ of $0$, choose finitely many points $x_1,\dots,x_m\in K$ with $K\subseteq\bigcup_j(x_j+V)$, and let $K_V$ be the convex hull of $x_1,\dots,x_m$, a compact convex subset of a finite-dimensional subspace.
- On $K_V$ define $\Phi_V(x)=(\Phi(x)+V)\cap K_V$; it has nonempty convex values and closed graph, so the finite-dimensional theorem gives $x_V\in\Phi_V(x_V)$.
- Direct the neighborhoods $V$ by reverse inclusion, take a cluster point $x$ of the net $(x_V)$ in the compact set $K$, and use the closed graph of $\Phi$ to conclude $x\in\Phi(x)$.

## Sources

- Ky Fan, "Fixed-point and minimax theorems in locally convex topological linear spaces", *Proceedings of the National Academy of Sciences* 38(2):121–126, 1952, [doi:10.1073/pnas.38.2.121](https://doi.org/10.1073/pnas.38.2.121), Theorem 1, p. 122, for upper semicontinuous maps with nonempty closed convex values; on a compact set this is the closed-graph condition above.
- I. L. Glicksberg, "A Further Generalization of the Kakutani Fixed Point Theorem, with Application to Nash Equilibrium Points", *Proceedings of the American Mathematical Society* 3(1):170–174, 1952, [doi:10.1090/s0002-9939-1952-0046638-5](https://doi.org/10.1090/s0002-9939-1952-0046638-5), Section 1, Theorem, p. 171.
