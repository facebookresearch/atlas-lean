# Garrod-Percus P and Q Positivity Conditions

If a two-particle reduced density matrix $D$ comes from an ensemble of $N$-fermion states, then $D$ itself and the two-hole matrix $Q$, an explicit affine function of $D$, are positive semidefinite. These P and Q conditions are necessary for N-representability.

Let $r \ge N \ge 2$ be integers and let $a_1, \dots, a_r$ be annihilation operators on the fermionic Fock space over $\mathbb{C}^r$, obeying $a_i a_j^{\dagger} + a_j^{\dagger} a_i = \delta_{ij}$ and $a_i a_j + a_j a_i = 0$. Let $\Gamma$ be a density operator (Hermitian, positive semidefinite, trace one) on the $N$-particle space $\bigwedge^N \mathbb{C}^r$. For $1 \le i,j,k,l \le r$ define

$$
\gamma_{ij} = \mathrm{Tr}(\Gamma a_i^{\dagger} a_j), \qquad D_{ij;kl} = \mathrm{Tr}(\Gamma a_i^{\dagger} a_j^{\dagger} a_l a_k), \qquad Q_{ij;kl} = \mathrm{Tr}(\Gamma a_j a_i a_k^{\dagger} a_l^{\dagger}),
$$

and regard $D$ and $Q$ as $r^2 \times r^2$ matrices with row index $(i,j)$ and column index $(k,l)$. Then the following hold.

(a) (P condition) $D$ is Hermitian and positive semidefinite, antisymmetric in $(i,j)$ and in $(k,l)$, and $\sum_{i,j} D_{ij;ij} = N(N-1)$.

(b) (Q condition) $Q$ is Hermitian and positive semidefinite.

(c) The one-particle matrix is a contraction of $D$: $\gamma_{ij} = \frac{1}{N-1} \sum_{m=1}^{r} D_{im;jm}$.

(d) $Q$ is determined by $D$ and $\gamma$ through

$$
Q_{ij;kl} = \delta_{ik}\delta_{jl} - \delta_{il}\delta_{jk} - \delta_{ik}\gamma_{lj} + \delta_{il}\gamma_{kj} + \delta_{jk}\gamma_{li} - \delta_{jl}\gamma_{ki} + D_{kl;ij},
$$

so by (c) both conditions are constraints on $D$ alone.

(e) (Variational lower bound) Let $h$ be a Hermitian $r \times r$ matrix, let $v_{ijkl}$ be complex numbers with $v_{klij} = \overline{v_{ijkl}}$, and set $H = \sum_{i,j} h_{ij} a_i^{\dagger} a_j + \frac{1}{2} \sum_{i,j,k,l} v_{ijkl} a_i^{\dagger} a_j^{\dagger} a_l a_k$ on $\bigwedge^N \mathbb{C}^r$. Let $\mathcal{A}$ be the set of complex arrays $D$ that are Hermitian, antisymmetric in each index pair, satisfy $\sum_{i,j} D_{ij;ij} = N(N-1)$, and satisfy (a) and (b) with $\gamma$ and $Q$ defined from $D$ by (c) and (d). Then $\mathcal{A}$ is nonempty and compact, and

$$
\min_{D \in \mathcal{A}} \Big( \sum_{i,j} h_{ij} \gamma_{ij} + \frac{1}{2} \sum_{i,j,k,l} v_{ijkl} D_{ij;kl} \Big) \le E_0(H),
$$

where $E_0(H)$ is the smallest eigenvalue of $H$.

## Context

The P and Q conditions of Garrod and Percus are the first systematic necessary conditions for N-representability of two-electron reduced density matrices. Imposing them in place of the intractable exact constraint turns the many-electron ground-state problem into a semidefinite program whose optimum is a rigorous lower bound to the energy.

## Depends on

None.

## Proof depends on

None.

## Expansion

Both $D$ and $Q$ are Gram matrices: with $B_{kl} = a_l a_k$ one has $D_{ij;kl} = \mathrm{Tr}(\Gamma B_{ij}^{\dagger} B_{kl})$, and with $C_{kl} = a_k^{\dagger} a_l^{\dagger}$ one has $Q_{ij;kl} = \mathrm{Tr}(\Gamma C_{ij}^{\dagger} C_{kl})$, so each quadratic form equals $\mathrm{Tr}(\Gamma X^{\dagger} X) \ge 0$ for a suitable operator $X$. Part (c) uses that $\sum_m a_m^{\dagger} a_m$ acts as $N-1$ on $(N-1)$-particle vectors, and (d) follows by moving annihilators to the right with the anticommutation relations. Part (e) holds because the energy of every density operator is the stated linear functional of its own $D$, which lies in $\mathcal{A}$; compactness follows from positivity with fixed trace. Needed foundations: the finite-dimensional CAR algebra and its $N$-particle sectors, positivity of ensemble Gram matrices, the normal-ordering identity, and existence of minima of linear functionals on compact sets.

## Sources

- [C. Garrod and J. K. Percus, Reduction of the N-particle variational problem, J. Math. Phys. 5 (1964) 1756-1776](https://doi.org/10.1063/1.1704098)
