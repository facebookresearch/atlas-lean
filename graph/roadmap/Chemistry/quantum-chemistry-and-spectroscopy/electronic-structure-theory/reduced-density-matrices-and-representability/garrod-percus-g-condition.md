# Garrod-Percus G (Particle-Hole) Condition

For every ensemble N-representable two-particle reduced density matrix, the particle-hole matrix $G$, an explicit affine function of the two- and one-particle matrices, is positive semidefinite.

Let $r \ge N \ge 2$ be integers and let $a_1, \dots, a_r$ be annihilation operators on the fermionic Fock space over $\mathbb{C}^r$, obeying $a_i a_j^{\dagger} + a_j^{\dagger} a_i = \delta_{ij}$ and $a_i a_j + a_j a_i = 0$. Let $\Gamma$ be a density operator (Hermitian, positive semidefinite, trace one) on $\bigwedge^N \mathbb{C}^r$, and for $1 \le i,j,k,l \le r$ put

$$
\gamma_{ij} = \mathrm{Tr}(\Gamma a_i^{\dagger} a_j), \qquad D_{ij;kl} = \mathrm{Tr}(\Gamma a_i^{\dagger} a_j^{\dagger} a_l a_k), \qquad G_{ij;kl} = \mathrm{Tr}(\Gamma a_i^{\dagger} a_j a_l^{\dagger} a_k).
$$

Regard $G$ as an $r^2 \times r^2$ matrix with row index $(i,j)$ and column index $(k,l)$. Then:

(a) $G$ is Hermitian and positive semidefinite;

(b) $G$ is determined by $\gamma$ and $D$ through

$$
G_{ij;kl} = \delta_{jl} \gamma_{ik} + D_{il;jk};
$$

(c) since $\gamma_{ij} = \frac{1}{N-1} \sum_{m=1}^{r} D_{im;jm}$, the condition $G \succeq 0$ is a constraint on $D$ alone.

## Context

The G condition expresses positivity of particle-hole excitation amplitudes, as opposed to the pair amplitudes of the P and Q conditions. Together with P and Q it forms the PQG relaxation, the standard set of two-positivity constraints used in variational two-electron reduced density matrix calculations.

## Depends on

None.

## Proof depends on

None.

## Expansion

With $E_{kl} = a_l^{\dagger} a_k$ one has $E_{ij}^{\dagger} = a_i^{\dagger} a_j$, so $G_{ij;kl} = \mathrm{Tr}(\Gamma E_{ij}^{\dagger} E_{kl})$ is a Gram matrix and its quadratic form equals $\mathrm{Tr}(\Gamma X^{\dagger} X) \ge 0$ with $X = \sum c_{kl} E_{kl}$. Formula (b) follows from $a_j a_l^{\dagger} = \delta_{jl} - a_l^{\dagger} a_j$ followed by $a_j a_k = -a_k a_j$, which turns $a_i^{\dagger} a_j a_l^{\dagger} a_k$ into $\delta_{jl} a_i^{\dagger} a_k + a_i^{\dagger} a_l^{\dagger} a_k a_j$. Part (c) is the partial-trace identity, using that the number operator equals $N-1$ on $(N-1)$-particle vectors. The needed foundations are the finite-dimensional CAR algebra, positivity of Gram matrices of density operators, and the contraction identity relating $\gamma$ to $D$.

## Sources

- [C. Garrod and J. K. Percus, Reduction of the N-particle variational problem, J. Math. Phys. 5 (1964) 1756-1776](https://doi.org/10.1063/1.1704098)
- [D. A. Mazziotti (ed.), Reduced-Density-Matrix Mechanics: With Application to Many-Electron Atoms and Molecules, Adv. Chem. Phys. 134, Wiley (2007), Ch. 1](https://doi.org/10.1002/9780470106600)
