# Generic convergence of the positive feedback loop

**Generic convergence of the positive feedback loop** (after Angeli–Sontag 2004, Theorem 3,
second part; convergence to a single equilibrium is stronger than the source's convergence to the
set of equilibria, while the $C^1$ regularity of $f$ and $h$ (the source assumes $f$
differentiable), $h(X)\subseteq U$ and that $U$ has no isolated points are assumptions the source
does not state). Consider a single-input single-output system with input set
$U \subseteq \mathbb{R}$, positivity cone $K$, state space $X$ equal to the closure of its interior,
$C^1$ vector field $f$
and output map $h$, and a solution map $\varphi$ giving, for every $\xi \in X$ and every input $u$,
the unique solution from $\xi$ on $[0, \infty)$ that stays in $X$; suppose it is monotone, with a
non-degenerate input-to-state characteristic $k^X$ on $U$. Assume $h(X) \subseteq U$ and that $U$
has no isolated points, so that the derivative $(k^Y)'(u)$ of $k^Y = h \circ k^X$ within $U$ is
determined by $k^Y$ on $U$, and let $\psi(t, \xi)$ be the solution map of the closed loop
$\dot x = f(x, h(x))$: for $\xi \in X$, $t \mapsto \psi(t, \xi)$ is a solution on $[0, \infty)$
that stays in $X$. Suppose $k^Y$ has non-degenerate fixed points on $U$ (derivatives within $U$),
the closed loop is strongly monotone (for $\xi_1, \xi_2 \in X$, $\xi_1 - \xi_2 \in K$ and
$\xi_1 \ne \xi_2$ imply $\psi(t, \xi_1) - \psi(t, \xi_2) \in \operatorname{int} K$ for every
$t > 0$), and every closed-loop trajectory from $X$ is bounded. Then for Lebesgue-almost every
$\xi \in X$ there is a fixed point $u \in U$ of $k^Y$ with $(k^Y)'(u) < 1$ such that
$\psi(t, \xi) \to k^X(u)$ as $t \to \infty$ (the convergence to a single equilibrium is derived
here; the source states convergence to the set of equilibria).

The source's version (Theorem 3, second part): "Moreover, if $k^{\mathcal{Y}}$ has non-degenerate
fixed points, the closed-loop system is strongly monotone, and all trajectories are bounded, then
for almost all initial conditions, solutions converge to the set of equilibria of (5) corresponding
to inputs for which ${k^{\mathcal{Y}}}^{\prime}(u)<1$." (italics not reproduced)

## Sources

- D. Angeli, E. D. Sontag, Systems Control Lett. 51 (2004) 185–202, Theorem 3 (arXiv:q-bio/0309002), read as arXiv:q-bio/0309002v1, Theorem 3 and its proof in Section 7.
