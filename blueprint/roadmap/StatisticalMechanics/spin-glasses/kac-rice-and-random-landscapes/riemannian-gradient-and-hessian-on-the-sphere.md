# Riemannian gradient and Hessian on the sphere

For any $C^2$ ambient function $F$ on $\mathbb{R}^N$ restricted to $S^{N-1}(r)$, the Riemannian gradient is the tangential projection of $\nabla F$, and the Riemannian Hessian subtracts the radial derivative times $r^{-1} I_{N-1}$; for homogeneous degree-$p$ polynomials, this radial shift equals $-p r^{-2} F(\sigma) I_{N-1}$.

Let $N \ge 2$ be a natural number, $r > 0$, and let $F : \mathbb{R}^N \to \mathbb{R}$ be twice continuously differentiable on an open set $U$ containing the sphere $S^{N-1}(r) = \{\sigma \in \mathbb{R}^N : \|\sigma\|_2 = r\}$. For $\sigma \in S^{N-1}(r)$, let $T_\sigma S^{N-1}(r) = \{\tau \in \mathbb{R}^N : \langle \tau, \sigma \rangle = 0\}$ be the tangent space, and let $P_\sigma := I_N - r^{-2} \sigma \sigma^\top$ be the orthogonal projection onto $T_\sigma S^{N-1}(r)$.

To realize the induced round-metric derivatives at an arbitrary positive radius, let $i_\sigma:T_\sigma S^{N-1}(r)\hookrightarrow\mathbb{R}^N$ be inclusion, let $Q_\sigma:\mathbb{R}^N\to T_\sigma S^{N-1}(r)$ be orthogonal projection, and write $P_\sigma=i_\sigma Q_\sigma$. Define the radially constant extension $G(x)=F((r/\|x\|_2)x)$ for $x\ne0$, with $G(0)=F(0)$. Use $\nabla_{\mathbb S}F(\sigma)=Q_\sigma\nabla G(\sigma)$ and $\nabla_{\mathbb S}^2F(\sigma)=Q_\sigma D(\nabla G)(\sigma)i_\sigma$; all these derivatives are evaluated at $\sigma\ne0$. The ambient Hessian is $\nabla^2F(\sigma)=D(\nabla F)(\sigma)$, and its projected tangent operator is $Q_\sigma\nabla^2F(\sigma)P_\sigma i_\sigma$.

**Lemma (Spherical Riemannian derivatives).**

1. (Riemannian gradient and Hessian.) With respect to the induced round metric on $S^{N-1}(r)$, the Riemannian gradient $\nabla_{\mathbb{S}} F(\sigma) \in T_\sigma S^{N-1}(r)$ and the Riemannian Hessian $\nabla_{\mathbb{S}}^2 F(\sigma) : T_\sigma S^{N-1}(r) \to T_\sigma S^{N-1}(r)$ satisfy

$$
\nabla_{\mathbb{S}} F(\sigma) = P_\sigma \nabla F(\sigma) = \nabla F(\sigma) - \frac{\langle \sigma, \nabla F(\sigma) \rangle}{r^2}\, \sigma,
$$

$$
\nabla_{\mathbb{S}}^2 F(\sigma) = P_\sigma \bigl(\nabla^2 F(\sigma)\bigr) P_\sigma - \frac{\langle \sigma, \nabla F(\sigma) \rangle}{r^2}\, I_{T_\sigma S^{N-1}(r)},
$$

where $\nabla F$ and $\nabla^2 F$ are the ambient Euclidean gradient and Hessian on $\mathbb{R}^N$. The gradient equality identifies a tangent vector with its ambient inclusion, and the Hessian equality restricts both sides to the tangent space.

2. (Stationarity condition.) A point $\sigma \in S^{N-1}(r)$ is a critical point of $F|_{S^{N-1}(r)}$ ($\nabla_{\mathbb{S}} F(\sigma) = 0$) if and only if $\nabla F(\sigma)$ is parallel to $\sigma$, i.e., $\nabla F(\sigma) = \mu \sigma$ with Lagrange multiplier $\mu = r^{-2} \langle \sigma, \nabla F(\sigma) \rangle$. Equivalently, the ambient gradient is $c\sigma$ for some real scalar $c$.

3. (Euler homogeneity simplification.) If $F$ is homogeneous of real degree $p \ge 1$ on $\mathbb{R}^N$, meaning $F(tx)=t^pF(x)$ for every real $t>0$ and $x\in\mathbb{R}^N$, then Euler's identity gives $\langle \sigma, \nabla F(\sigma) \rangle = p F(\sigma)$ and the Hessian at radius $r$ is

$$
\nabla_{\mathbb S}^2F(\sigma)=P_\sigma\bigl(\nabla^2F(\sigma)\bigr)P_\sigma-\frac{p F(\sigma)}{r^2}I_{T_\sigma S^{N-1}(r)}.
$$

Thus on $S^{N-1}(\sqrt{N})$ ($r^2 = N$):

$$
\nabla_{\mathbb{S}}^2 F(\sigma) = P_\sigma \bigl(\nabla^2 F(\sigma)\bigr) P_\sigma - \frac{p}{N}\, F(\sigma)\, I_{T_\sigma S^{N-1}(\sqrt{N})}.
$$

In particular, if $r^2=N$ and $F(\sigma)=Nu$, the spherical Hessian equals the projected ambient Hessian minus $pu$ times the identity on the tangent space.

## Background

- [Pure spherical p-spin Hamiltonian and critical-point counters](pure-spherical-p-spin-hamiltonian.md): homogeneous degree-$p$ spherical spin-glass Hamiltonian on $S^{N-1}(\sqrt{N})$

## Sources

- A. Auffinger, G. Ben Arous, and J. Černý, “Random Matrices and Complexity of Spin Glasses,” *CPAM* 66 (2013), 165–201. [Author copy](https://arxiv.org/abs/1003.1129v2), (3.8)–(3.9): the conditional Hessian shift for the pure spherical spin model.
- G. Ben Arous, S. Mei, A. Montanari, and M. Nica, “The Landscape of the Spiked Tensor Model,” *CPAM* 72 (2019), 2282–2330. [Author copy](https://arxiv.org/html/1711.05424v2), §4.3, (66)–(67): the projected gradient and Hessian of the spiked tensor objective on the unit sphere. These passages do not prove the full statement above for arbitrary radius and real homogeneity degree.
