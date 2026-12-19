# Quorum-sensing network with node types

Nodes $i \in \iota$ of types $\gamma(i)$ with
states $x_i(t) \in E$ and a shared medium with state $z(t) \in D$: on $[0, \infty)$, every node
solves $\dot x_i = f_{\gamma(i)}(x_i, z, t)$ and the medium solves
$\dot z = g(z, \Psi(x_1, \dots), t)$, each with its derivative within $[0, \infty)$.

## Sources

- introduced here, for the network (10) of G. Russo and J.-J. E. Slotine, "Global convergence of quorum-sensing networks", Phys. Rev. E 82 (2010), 041919; numbering of arXiv:1003.5704v2 (the version read), §3.2, which is stated there for $N$ nodes of $s$ types with states in $\mathbb{R}^{n_{\gamma(i)}}$, a medium in $\mathbb{R}^d$, smooth $f_\gamma$ and $g$, and a coupling $\Psi$ into $\mathbb{R}^d$.
