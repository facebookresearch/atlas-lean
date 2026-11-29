# Angular momentum from rotation invariance

**Theorem.** For $N$ particles in $\mathbb{R}^3$ with Lagrangian $\sum_i \tfrac12 m_i |\dot x_i|^2 - V(x_1, \dots, x_N)$ and a potential invariant under simultaneous rotations, the total angular momentum $\sum_i m_i\, x_i \times \dot x_i$ is constant along every solution; each component is the Noether charge of a rotation.

Setting. $m_1, \dots, m_N > 0$; $V : (\mathbb{R}^3)^N \to \mathbb{R}$ of class $C^2$ with $V(R x_1, \dots, R x_N) = V(x_1, \dots, x_N)$ for every $R \in SO(3)$; $L = \sum_i \tfrac12 m_i |\dot x_i|^2 - V$ on $U = (\mathbb{R}^3)^N$ as in [Noether's theorem for point symmetries](noether-point-symmetry-charge.md).

1. For each $\omega \in \mathbb{R}^3$, the field $\xi_\omega(x_1, \dots, x_N) = (\omega \times x_1, \dots, \omega \times x_N)$ satisfies condition $(\ast)$ of that page with $F = 0$.
2. Its Noether charge is $\partial_v L \cdot \xi_\omega = \omega \cdot J$ with $J = \sum_i m_i\, x_i \times \dot x_i$.
3. Hence $J$ is constant along every solution. If $V$ is invariant only under rotations about one axis $\hat n$, only $\hat n \cdot J$ is conserved.

## Depends on

- [Noether's theorem for point symmetries of a mechanical Lagrangian](noether-point-symmetry-charge.md)

## Proof depends on

- [Noether's theorem for point symmetries of a mechanical Lagrangian](noether-point-symmetry-charge.md)

## Expansion

Differentiating $V(e^{s\Omega} x_1, \dots, e^{s\Omega} x_N) = V(x)$ at $s = 0$, where $\Omega y = \omega \times y$, gives $\sum_i \partial_{x_i} V \cdot (\omega \times x_i) = 0$. The kinetic term contributes $\sum_i m_i \dot x_i \cdot (\omega \times \dot x_i) = 0$, so the left side of $(\ast)$ vanishes. Then $\partial_v L \cdot \xi_\omega = \sum_i m_i \dot x_i \cdot (\omega \times x_i) = \omega \cdot \sum_i m_i\, x_i \times \dot x_i$. Central and pairwise potentials $V = \sum_{i<j} U_{ij}(|x_i - x_j|) + \sum_i W_i(|x_i|)$ are rotation invariant; the same argument with translations $\xi = (a, \dots, a)$ gives conservation of total momentum when $V$ is translation invariant. At the revision Atlas pins, PhyslibAlpha treats the single-particle central-force case in Hamiltonian form, through Poisson brackets of the angular-momentum components such as `poissonBracket_angularMomentumZ_hamiltonian` in [`PhyslibAlpha/ClassicalMechanics/CentralForce/AngularMomentum.lean`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/CentralForce/AngularMomentum.lean#L268); this page derives the many-body law from the Lagrangian Noether theorem.

## Sources

- E. Noether, "Invariante Variationsprobleme", Nachrichten von der Gesellschaft der Wissenschaften zu Göttingen, Mathematisch-Physikalische Klasse 1918, 235–257. https://eudml.org/doc/59024
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Springer, 1989, Chapter 4. https://doi.org/10.1007/978-1-4757-2063-1
