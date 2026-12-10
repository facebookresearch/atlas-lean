# Contraction criterion for quorum-sensing synchronization

**Contraction.** A system $\dot x = f(x,t)$ on $\mathbb{R}^m$ is *contracting* if any two trajectories converge to each other exponentially. A sufficient condition is that for some constant invertible $\Theta$ the generalized Jacobian $F = \Theta\,\frac{\partial f}{\partial x}\,\Theta^{-1}$ satisfies $\mu(F(x,t)) \le -\lambda < 0$ for all $x$ and $t \ge 0$, where $\mu$ is a matrix measure (logarithmic norm) induced by a vector norm.

**Network.** $N$ nodes (e.g. bacteria) with states $x_i \in \mathbb{R}^n$ do not interact directly but through a shared medium $z \in \mathbb{R}^d$ (e.g. the concentration of an autoinducer), which has its own dynamics:

$$\dot x_i = f(x_i, z, t), \quad i = 1,\dots,N, \qquad \dot z = g\big(z, \Psi(x_1,\dots,x_N), t\big).$$

**Theorem.**
1. (Homogeneous nodes) If $x \mapsto f(x, v(t), t)$ is contracting for every input $v(t) \in \mathbb{R}^d$ (uniformly), then all node trajectories converge globally exponentially towards each other, $|x_i(t) - x_j(t)| \to 0$, whatever the medium dynamics $g$ and coupling $\Psi$.
2. (Heterogeneous nodes) If nodes of type $\gamma(i)$ follow $\dot x_i = f_{\gamma(i)}(x_i,z,t)$ with each $f_\gamma(\cdot,v(t),t)$ contracting for every input, the network achieves *concurrent synchronization*: nodes of the same type converge to each other.
3. (Groups with local media: within-group synchronization) Suppose the nodes form groups $G_1,\dots,G_s$, each communicating over its own medium $z_p\in\mathbb R^d$, and the media are coupled to neighbouring groups $N_p$ (the source's network (12)):

$$\dot x_i = f_p(x_i, z_p, t)\quad (x_i\in G_p), \qquad \dot z_p = g_p\big(z_p, \Psi(X_p), t\big) + \sum_{j\in N_p}\big[\phi_p(z_j) - \phi_p(z_p)\big],$$

where $X_p$ stacks the states of $G_p$. If each $x \mapsto f_p(x, v(t), t)$ is contracting for every input $v(t) \in \mathbb{R}^d$ (uniformly), then the nodes within each group $G_p$ converge globally exponentially to each other, whatever the medium dynamics $g_p$ and inter-group couplings $\phi_p$.

## Expansion

The proof uses partial contraction: the virtual system $\dot y = f(y, z(t), t)$, with the actual medium trajectory $z(t)$ treated as an exogenous input, is contracting in $y$ and has every $x_i(t)$ as a particular solution. Contraction makes all its solutions converge exponentially to one another, so all $x_i$ do, without needing any property of $z$ beyond existence. Applying the same argument inside each group $G_p$ with $z_p(t)$ as the exogenous input yields item 3 (the source's Theorem 4 applied within each group).

*Note on the source's Theorem 6 (cross-group synchronization).* Russo and Slotine's Theorem 6 further claims concurrent synchronization across distinct groups $G_p$ under input-equivalence of autonomous-level nodes, contraction of each $f_p(\cdot,v,t)$ and $g_p(\cdot,v,t)$, and bounded $\partial f_p/\partial z_p$. That cross-group claim is false as stated: take two isolated one-node groups ($N_p = \emptyset$, so input-equivalence is vacuous) with $f(x,z,t) = -x + z$, $\Psi(x) = 3x^2/(1+x^2)$, and $g(z,v,t) = -z + v$. Both $f$ and $g$ have Jacobian $-1$ and $\partial f/\partial z = 1$, yet the coupled $(x,z)$ system has two distinct stable equilibria, $(0,0)$ and $((3+\sqrt{5})/2, (3+\sqrt{5})/2)$, so two groups initialized at these equilibria never converge. In the source's proof, $v_p(t) := \Psi(X_p)$ in the virtual system is treated as an exogenous input, which can differ between groups. Item 3 therefore states only the within-group synchronization guaranteed by contraction of $f_p$.

## Sources

- Giovanni Russo and Jean-Jacques E. Slotine, "Global convergence of quorum-sensing networks", Phys. Rev. E 82 (2010) 041919, arXiv:1003.5704, Section 2, Theorems 1-3, and Section 3, Theorems 4-5 (Theorem 6 omitted; see Expansion), <https://doi.org/10.1103/PhysRevE.82.041919>, <https://doi.org/10.48550/arXiv.1003.5704>.
