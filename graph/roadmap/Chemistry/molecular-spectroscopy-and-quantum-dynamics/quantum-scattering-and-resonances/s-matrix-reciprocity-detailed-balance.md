# S-Matrix Reciprocity and Microscopic Detailed-Balance Theorem

Time-reversal invariance makes every collision amplitude equal to that of the time-reversed collision; with rotational invariance the fixed-J S-matrix is symmetric, and level-averaged cross sections obey the microscopic detailed-balance relation.

Let $H$ be a multichannel (possibly rearrangement) Hamiltonian on a Hilbert space $\mathcal{H}$ whose wave operators $\Omega_{\pm}$ exist and are asymptotically complete, so that the scattering operator $S=\Omega_-^{*}\Omega_+$ is unitary on the asymptotic channel space. Let $\Theta$ be an antiunitary operator with $\Theta H=H\Theta$ and $\Theta H_c=H_c\Theta$ for every channel Hamiltonian $H_c$.

1. (Reciprocity.) For all asymptotic states $\varphi,\psi$,

    $$
    \langle\psi,S\varphi\rangle=\langle\Theta\varphi,S\,\Theta\psi\rangle .
    $$

2. (Symmetry.) Suppose moreover that $H$ is rotation invariant and $\Theta^2=1$. Fix a total energy $E$ and total angular momentum $J$, and let $\{|\gamma\rangle\}$ be the open channels at $E$ with angular momentum $J$, labelled by internal state and orbital quantum numbers and phased so that $\Theta$ fixes each energy-normalized channel state of magnetic quantum number $M$ up to the standard factor relating $M$ to $-M$. Then the on-shell matrix $S^J(E)=(S^J_{\gamma'\gamma}(E))$ is unitary and symmetric: $S^J(E)^{T}=S^J(E)$.

3. (Detailed balance.) Let $\alpha,\beta$ be distinct internal levels, open at $E$, with degeneracies $g_\alpha,g_\beta\ge1$ and channel wavenumbers $k_\alpha,k_\beta>0$, and let $\gamma\in\alpha$ mean that channel $\gamma$ has internal state in level $\alpha$. Define the level-averaged integral cross section

$$
\sigma(\alpha\to\beta;E)=\frac{\pi}{g_\alpha k_\alpha^2}\sum_{J}(2J+1)\sum_{\gamma\in\alpha}\sum_{\gamma'\in\beta}\left|S^J_{\gamma'\gamma}(E)\right|^2 .
$$

Then

$$
g_\alpha k_\alpha^2\,\sigma(\alpha\to\beta;E)=g_\beta k_\beta^2\,\sigma(\beta\to\alpha;E).
$$

## Context

Detailed balance links forward and reverse inelastic and reactive cross sections and, after thermal averaging, the forward and reverse rate constants through the equilibrium constant, a basic consistency condition in chemical kinetics.

## Depends on

None.

## Proof depends on

None.

## Expansion

Intertwining gives $\Theta\Omega_{\pm}=\Omega_{\mp}\Theta$, since time reversal exchanges the limits $t\to\pm\infty$; hence $\Theta S\Theta^{-1}=S^{*}$, and antiunitarity $\langle\Theta x,\Theta y\rangle=\langle y,x\rangle$ yields Part 1. With a basis fixed by $\Theta$, Part 1 says $S_{\gamma'\gamma}=S_{\gamma\gamma'}$; rotation invariance makes $S$ block diagonal in $(J,M)$ and independent of $M$, and the $M\to-M$ phase cancels. Part 3 follows by exchanging the two finite sums using symmetry, since the prefactors multiply to $\pi$ on both sides. Prerequisites are multichannel wave operators with asymptotic completeness, antiunitary operator calculus, and the partial-wave reduction of the on-shell S-matrix.

## Sources

- R. G. Newton, Scattering Theory of Waves and Particles, 2nd ed., Springer (1982), Ch. 15-17: [doi:10.1007/978-3-642-88128-2](https://doi.org/10.1007/978-3-642-88128-2)
