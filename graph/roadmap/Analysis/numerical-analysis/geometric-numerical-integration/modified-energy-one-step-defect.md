# One-step defect of the truncated modified Hamiltonian

Let $d\ge1$ be an integer, $V\subseteq\mathbb R^{2d}$ a nonempty, simply connected open set, and $H:V\to\mathbb R$ smooth. Let $\Phi_h(y)$ be a one-step map, jointly smooth and symplectic on a neighborhood of $\{0\}\times V$, with $\Phi_0(y)=y$ and $\left.\partial_h\Phi_h(y)\right|_{h=0}=J^{-1}\nabla H(y)$. Use the canonical matrix $J$ and the symplecticity condition of the [Hamiltonian modified-equation theorem](hamiltonian-modified-equation.md). Fix an integer $N\ge1$ and choose a truncated modified Hamiltonian $\widetilde H_{N,h}=H+\sum_{j=2}^N h^{j-1}H_j$, with the functions $H_j$ chosen as in that theorem, independently of $h$, and the sum taken as zero for $N=1$. For every nonempty compact $K\subset V$ there are constants $B>0$ and $\delta>0$ such that $\Phi_h(y)\in V$ and

$$|\widetilde H_{N,h}(\Phi_h(y))-\widetilde H_{N,h}(y)|\le B h^{N+1}$$

for every $y\in K$ and $0<h\le\delta$. The constants may depend on the method, the Hamiltonian, $K$, and $N$, but not on $h$ or $y$.

## Depends on

- [Hamiltonian structure of truncated modified equations](hamiltonian-modified-equation.md)

## Proof depends on

- [Truncated modified equation of a one-step method](truncated-modified-equation.md)

## Sources

- E. Hairer, C. Lubich and G. Wanner, Geometric numerical integration illustrated by the Störmer–Verlet method, Acta Numerica 12 (2003), 399–450, doi:10.1017/S0962492902000144, hal-04957214v1, Section 5.1, first proof of Theorem 5.1, one-step modified-energy estimate.
