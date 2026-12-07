# IFFL or PFBL condition at a non-input output

This page concerns a system with one scalar input acting on the first variable $x_1$, where the output is another variable $x_j$. It asks which paths and loops of the system's J-graph must be present before the steady-state dose response of $x_j$ can depend on the input, have a vanishing derivative, or change direction.

**Setting.** Consider $\dot{\mathbf x}=\mathbf f(\mathbf x)+\hat{\mathbf e}_1g(u)$ on $\mathcal X\subset\mathbb R^n$ with output $y=x_j$, where $\mathbf x=(x_1,\dots,x_n)$ is the state, $u$ is a scalar input, $\hat{\mathbf e}_1$ is the first standard basis vector of $\mathbb R^n$, $\mathbf f\in C^1$, every Jacobian entry $\partial f_i/\partial x_k$ has a constant sign on $\mathcal X$, $\partial f_i/\partial x_i<0$, and $\partial_ug\ne0$ has constant sign; the input $u$ acts only on $x_1$. A steady state for the input value $u_0$ is a point $\mathbf x_0\in\mathcal X$ with $\mathbf f(\mathbf x_0)+\hat{\mathbf e}_1g(u_0)=\mathbf 0$. Assumption (A0): for every $u_0$ there is a steady state with invertible Jacobian $\partial\mathbf f/\partial\mathbf x$, so steady-state curves $\mathbf x^*(u)$ exist by the implicit function theorem; these are continuously differentiable curves of steady states, and $x_j^*(u)$ is the $j$-th component of $\mathbf x^*(u)$.

The *J-graph* $G$ has a signed edge $k\to i$whenever $\partial f_i/\partial x_k\ne0$, positive when $\partial f_i/\partial x_k>0$ and negative when $\partial f_i/\partial x_k<0$, together with an input edge into $x_1$ and an output edge from $x_j$. The sign of a set of edges is the product of the signs of its edges. A *path* is a directed path that repeats no node. A *cycle* is a directed path that returns to its first node and repeats no other node. A *feedback loop* is a cycle with at least two edges, and PFBL denotes a positive feedback loop, one whose sign is positive. An I/O path is a directed path from $x_1$ to $x_j$. IFFL denotes an incoherent feedforward loop from $x_1$ to $x_j$: two different paths from $x_1$ to $x_j$ with opposite signs. A PFBL is *vertex-disjoint* from an I/O path if the two share no node.

The system is *quasi-adaptive* if $\partial_ux_j^*(u_0)=0$ for some $u_0$, and *biphasic* if $\partial_ux_j^*$ takes both signs.

**Theorem.** Under (A0) with output $x_j$, $j\ne1$: if $G$ has no I/O path, $x_j^*(u)$ does not depend on $u$; if there is an I/O path but neither an IFFL from $x_1$ to $x_j$ nor a PFBL vertex-disjoint from some I/O path, the system cannot be quasi-adaptive nor biphasic.

## Expansion

Differentiating $\mathbf f(\mathbf x^*(u))+\hat{\mathbf e}_1g(u)=0$ gives $\partial_u\mathbf x^*=-J^{-1}\hat{\mathbf e}_1\partial_ug$, so by Cramer's rule $\partial_ux_j^*$ is proportional to the minor $J[\hat1,\hat j]$ divided by $\det J$. If the symbolic minor is a polynomial in the Jacobian entries with no mixed signs, it can never vanish and quasi-adaptation and biphasic response are impossible. A non-principal minor $J[\hat1,\hat j]$ expands over I/O paths times cycle covers of the remaining nodes, which produces the IFFL and disjoint-PFBL conditions.

## Sources

- P. Y. Yu, E. D. Sontag, "A necessary condition for nonmonotonic dose response, with an application to a kinetic proofreading model", *2024 IEEE 63rd Conference on Decision and Control (CDC)* (2024), 4823–4829, Theorem 3.6, <https://doi.org/10.1109/cdc56724.2024.10886687> (preprint arXiv:2403.13862).
