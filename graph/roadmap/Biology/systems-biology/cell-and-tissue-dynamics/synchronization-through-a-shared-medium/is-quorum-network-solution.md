# Quorum-sensing network

Nodes $i \in \iota$ with states $x_i(t) \in E$ that do not
interact directly but through a shared medium with state $z(t) \in D$: on $[0, \infty)$, every
node solves $\dot x_i = f(x_i, z, t)$ and the medium solves $\dot z = g(z, \Psi(x_1, \dots), t)$,
each with its derivative within $[0, \infty)$.

## Sources

- introduced here, for the network (7) of G. Russo and J.-J. E. Slotine, "Global convergence of quorum-sensing networks", Phys. Rev. E 82 (2010), 041919; numbering of arXiv:1003.5704v2 (the version read), §3.1, which is stated there for $N$ nodes with states in $\mathbb{R}^n$, a medium in $\mathbb{R}^d$, smooth $f$ and $g$, and a coupling $\Psi : \mathbb{R}^{Nn} \to \mathbb{R}^d$.
