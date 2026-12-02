# Fermi–Pasta–Ulam–Tsingou chain

The Fermi–Pasta–Ulam–Tsingou chain is a line of equal masses with fixed ends, joined by springs with weak quadratic or cubic corrections to Hooke's law. Its harmonic mode energies are conserved when the corrections vanish; the 1955 computation asked how fast the corrections spread energy among modes, and observed instead a near return to the initial mode.

Let $N \ge 1$ and $\alpha, \beta \in \mathbb{R}$. The chain has displacements $q = (q_1, \dots, q_N)$, momenta $p = (p_1, \dots, p_N)$, unit masses and unit linear stiffness, with fixed ends $q_0 = q_{N+1} = 0$. With the spring potential $V(r) = \tfrac12 r^2 + \tfrac{\alpha}{3} r^3 + \tfrac{\beta}{4} r^4$, its Hamiltonian and equations of motion are

$$
H(q, p) = \sum_{i=1}^{N} \frac{p_i^2}{2} + \sum_{i=0}^{N} V(q_{i+1} - q_i), \qquad \ddot q_i = V'(q_{i+1} - q_i) - V'(q_i - q_{i-1}) .
$$

The case $\beta = 0$ is the $\alpha$-chain and $\alpha = 0$ the $\beta$-chain. The normal-mode coordinates, frequencies and harmonic mode energies are, for $1 \le k \le N$,

$$
Q_k = \sqrt{\tfrac{2}{N+1}} \sum_{i=1}^{N} q_i \sin\frac{i k \pi}{N+1}, \quad P_k = \sqrt{\tfrac{2}{N+1}} \sum_{i=1}^{N} p_i \sin\frac{i k \pi}{N+1}, \quad \omega_k = 2 \sin\frac{k\pi}{2(N+1)}, \quad E_k = \tfrac12 \big( P_k^2 + \omega_k^2 Q_k^2 \big) .
$$

1. The map $(q, p) \mapsto (Q, P)$ is orthogonal and symplectic, and $\sum_k E_k = \sum_i \tfrac12 p_i^2 + \sum_{i=0}^{N} \tfrac12 (q_{i+1} - q_i)^2$, the quadratic part of $H$.
2. $H$ is constant along every solution. If $\beta > 0$, or $\alpha = \beta = 0$, every solution exists for all time.
3. If $\alpha = \beta = 0$, each $E_k$ is constant along every solution, so energy placed in one mode stays there.

For $N = 1$ the two bonds are $q_1$ and $-q_1$, so the cubic terms cancel and $H = \tfrac12 p_1^2 + q_1^2 + \tfrac{\beta}{2} q_1^4$; then $E_1 = \tfrac12 p_1^2 + q_1^2 = H - \tfrac{\beta}{2} q_1^4$, which is conserved when $\beta = 0$, whatever $\alpha$. For $N \ge 2$ and $\alpha$ or $\beta$ nonzero, not all $E_k$ are conserved: some $E_k$ varies along some solution, although particular modes or solutions may keep their energies. The expectation tested in the 1955 Los Alamos report was that energy started in the lowest mode would drift to all modes until the time averages of the $E_k$ became equal (equipartition). The reported computation found energy shared among a few low modes only, followed by a near return of almost all of it to the lowest mode; later accounts give about $157$ periods of that mode, with all but about $3\%$ of the energy back. That is a numerical observation for particular parameters and initial data, not a theorem about the chain.

The report's title page states that it was written by Fermi, Pasta and Ulam, and that the work was done by Fermi, Pasta, Ulam and Tsingou; Mary Tsingou coded and ran the computations on the MANIAC computer.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part 1: the matrix $S_{ik} = \sqrt{2/(N+1)} \sin(ik\pi/(N+1))$ is symmetric with $S^2 = I$ (orthogonality of the discrete sine basis), so applying it to $q$ and to $p$ is a symplectic change of variables. The columns of $S$ are eigenvectors of the fixed-end second-difference matrix with eigenvalues $-\omega_k^2$, which turns the quadratic part of $H$ into $\sum_k E_k$. Part 2: $\dot H = 0$ by Hamilton's equations; when $\beta > 0$ there is $c \ge 0$ with $V(r) \ge \tfrac12 r^2 - c$ for all $r$ (the quartic term dominates the cubic one), and $V(r) = \tfrac12 r^2$ when $\alpha = \beta = 0$; since $\sum_{i=0}^{N} (q_{i+1} - q_i)^2$ is positive definite in $q$ for fixed ends, the sublevel sets of $H$ are compact and solutions cannot escape in finite time. For the $\alpha$-chain with $\alpha \neq 0$ the potential is unbounded below and solutions of large energy can blow up. Part 3: in mode coordinates the harmonic chain is $N$ uncoupled oscillators $\ddot Q_k = -\omega_k^2 Q_k$. The [finite monatomic chain](../../../elasticity-and-structures/vibrations-of-a-monatomic-chain/chain-normal-mode-angular-frequency.md) gives the same dispersion law with periodic instead of fixed ends.

## Sources

- E. Fermi, J. Pasta and S. Ulam, "Studies of Nonlinear Problems. I", Los Alamos Scientific Laboratory report LA-1940 (May 1955); title page: work done by Fermi, Pasta, Ulam and Tsingou. [doi:10.2172/4376203](https://doi.org/10.2172/4376203)
- T. Dauxois, "Fermi, Pasta, Ulam, and a mysterious lady", *Physics Today* 61(1) (2008), 55–57; arXiv:0801.1590v1. [doi:10.1063/1.2835154](https://doi.org/10.1063/1.2835154)
- T. Dauxois, M. Peyrard and S. Ruffo, "The Fermi–Pasta–Ulam 'numerical experiment': history and pedagogical perspectives", *European Journal of Physics* 26 (2005), S3–S11; arXiv:nlin/0501053v2. [doi:10.1088/0143-0807/26/5/S01](https://doi.org/10.1088/0143-0807/26/5/S01)
