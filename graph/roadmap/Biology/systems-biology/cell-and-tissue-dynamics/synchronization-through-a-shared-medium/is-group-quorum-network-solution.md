# Quorum-sensing network with local media

Nodes $i \in \iota$ in groups
$\mathrm{grp}(i)$ with states $x_i(t) \in E$, and one medium per group $p$ with state
$z_p(t) \in D$, coupled to the media of the neighbouring groups $N_p$: on $[0, \infty)$, every
node solves $\dot x_i = f_p(x_i, z_p, t)$ for its group $p$, and every medium solves
$\dot z_p = g_p(z_p, \Psi_p(X_p), t) + \sum_{j \in N_p} (\varphi_p(z_j) - \varphi_p(z_p))$,
where $X_p$ collects the states of the nodes of group $p$, each with its derivative within
$[0, \infty)$.

## Sources

- introduced here, for the network (12) of G. Russo and J.-J. E. Slotine, "Global convergence of quorum-sensing networks", Phys. Rev. E 82 (2010), 041919; numbering of arXiv:1003.5704v2 (the version read), §3.3, which is stated there for $s$ groups of nodes with states in a space of each group's dimension, media in $\mathbb{R}^d$, one coupling $\Psi$ applied to the stack $X_p$ of each group's states, continuous couplings $\varphi_p : \mathbb{R}^d \to \mathbb{R}^d$ with diagonal Jacobians whose entries are nonnegative and bounded, and bounded partial derivatives $\partial f_p / \partial z$.
