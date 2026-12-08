# Riemannian gradient and Hessian on the sphere

For any $C^2$ ambient function $F$ on $\mathbb{R}^N$ restricted to $S^{N-1}(r)$, the Riemannian gradient is the tangential projection of $\nabla F$, and the Riemannian Hessian subtracts the radial derivative times $r^{-1} I_{N-1}$; for homogeneous degree-$p$ polynomials, this radial shift equals $-p r^{-2} F(\sigma) I_{N-1}$.

Let $N \ge 2$, $r > 0$, and let $F : \mathbb{R}^N \to \mathbb{R}$ be twice continuously differentiable in a neighborhood of the sphere $S^{N-1}(r) = \{\sigma \in \mathbb{R}^N : \|\sigma\|_2 = r\}$. For $\sigma \in S^{N-1}(r)$, let $T_\sigma S^{N-1}(r) = \{\tau \in \mathbb{R}^N : \langle \tau, \sigma \rangle = 0\}$ be the tangent space, and let $P_\sigma := I_N - r^{-2} \sigma \sigma^\top$ be the orthogonal projection onto $T_\sigma S^{N-1}(r)$.

**Lemma (Spherical Riemannian derivatives).**

1. (Riemannian gradient and Hessian.) With respect to the induced round metric on $S^{N-1}(r)$, the Riemannian gradient $\nabla_{\mathbb{S}} F(\sigma) \in T_\sigma S^{N-1}(r)$ and the Riemannian Hessian $\nabla_{\mathbb{S}}^2 F(\sigma) : T_\sigma S^{N-1}(r) \to T_\sigma S^{N-1}(r)$ satisfy

$$
\nabla_{\mathbb{S}} F(\sigma) = P_\sigma \nabla F(\sigma) = \nabla F(\sigma) - \frac{\langle \sigma, \nabla F(\sigma) \rangle}{r^2}\, \sigma,
$$

$$
\nabla_{\mathbb{S}}^2 F(\sigma) = P_\sigma \bigl(\nabla^2 F(\sigma)\bigr) P_\sigma - \frac{\langle \sigma, \nabla F(\sigma) \rangle}{r^2}\, I_{T_\sigma S^{N-1}(r)},
$$

where $\nabla F$ and $\nabla^2 F$ are the ambient Euclidean gradient and Hessian on $\mathbb{R}^N$.

2. (Stationarity condition.) A point $\sigma \in S^{N-1}(r)$ is a critical point of $F|_{S^{N-1}(r)}$ ($\nabla_{\mathbb{S}} F(\sigma) = 0$) if and only if $\nabla F(\sigma)$ is parallel to $\sigma$, i.e., $\nabla F(\sigma) = \mu \sigma$ with Lagrange multiplier $\mu = r^{-2} \langle \sigma, \nabla F(\sigma) \rangle$.

3. (Euler homogeneity simplification.) If $F$ is homogeneous of degree $p \ge 1$ on $\mathbb{R}^N$, then Euler's identity gives $\langle \sigma, \nabla F(\sigma) \rangle = p F(\sigma)$, so on $S^{N-1}(\sqrt{N})$ ($r^2 = N$):

$$
\nabla_{\mathbb{S}}^2 F(\sigma) = P_\sigma \bigl(\nabla^2 F(\sigma)\bigr) P_\sigma - \frac{p}{N}\, F(\sigma)\, I_{T_\sigma S^{N-1}(\sqrt{N})}.
$$

In particular, conditioning on the intensive energy $F(\sigma) = N u$ shifts the projected ambient Hessian by the deterministic scalar multiple $-p u\, I_{N-1}$.

## Depends on

None.

## Proof depends on

None.

## Background

- [Pure spherical p-spin Hamiltonian and critical-point counters](pure-spherical-p-spin-hamiltonian.md): homogeneous degree-$p$ spherical spin-glass Hamiltonian on $S^{N-1}(\sqrt{N})$

## Sources

- A. Auffinger, G. Ben Arous, and J. Černý, "Random Matrices and Complexity of Spin Glasses", *Communications on Pure and Applied Mathematics* 66 (2013), 165–201, §3.1, [doi:10.1002/cpa.21422](https://doi.org/10.1002/cpa.21422).
- G. Ben Arous, S. Mei, A. Montanari, and M. Nica, "The Landscape of the Spiked Tensor Model", *Communications on Pure and Applied Mathematics* 72 (2019), 2282–2330, §5.1, [doi:10.1002/cpa.21861](https://doi.org/10.1002/cpa.21861).
