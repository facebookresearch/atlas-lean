# Debye–Waller Factor and Mössbauer Recoilless Fraction in a Harmonic Crystal

In a harmonic crystal at thermal equilibrium, the thermal average of a phase linear in atomic displacements is exactly the exponential of minus half its mean square, which gives the Debye–Waller factor and the recoilless fraction; Lipkin's sum rule fixes the mean recoil energy.

Let a crystal of $N$ atoms with masses $M_j > 0$, equilibrium positions $\mathbf{R}_j$ and displacements $\mathbf{u}_j \in \mathbb{R}^3$ have the quantum Hamiltonian

$$
H = \sum_{j=1}^{N}\frac{\lvert\mathbf{p}_j\rvert^2}{2M_j} + \frac12\sum_{j,j'}\mathbf{u}_j\cdot\Phi_{jj'}\,\mathbf{u}_{j'},
$$

on $L^2(\mathbb{R}^{3N})$, where the real symmetric $3N \times 3N$ force-constant matrix $\Phi$ is positive definite (for example, a crystal with pinned boundary atoms). Fix $\beta > 0$, let $\langle A\rangle = \operatorname{Tr}(e^{-\beta H}A)/\operatorname{Tr}e^{-\beta H}$, and let $A(t) = e^{iHt/\hbar}Ae^{-iHt/\hbar}$.

1. (Bloch identity.) For every operator $B = \sum_j(\mathbf{a}_j\cdot\mathbf{u}_j + \mathbf{b}_j\cdot\mathbf{p}_j)$ with real vectors $\mathbf{a}_j, \mathbf{b}_j$,

    $$
    \langle e^{iB}\rangle = e^{-\langle B^2\rangle/2}.
    $$

2. (Debye–Waller factor.) For every $\mathbf{Q} \in \mathbb{R}^3$ and atom $j$, $\langle e^{i\mathbf{Q}\cdot\mathbf{u}_j}\rangle = e^{-W_j}$ with $2W_j = \langle(\mathbf{Q}\cdot\mathbf{u}_j)^2\rangle$, so the elastic (Bragg) scattering amplitude of atom $j$ is reduced in intensity by the factor $e^{-2W_j}$.

3. (Self-correlation and recoilless fraction.) For $\mathbf{k} \in \mathbb{R}^3$ the self-correlation function satisfies, for all real $t$,

    $$
    C_j(t) := \langle e^{-i\mathbf{k}\cdot\mathbf{u}_j(0)}e^{i\mathbf{k}\cdot\mathbf{u}_j(t)}\rangle = \exp\Big(-\langle(\mathbf{k}\cdot\mathbf{u}_j)^2\rangle + \langle(\mathbf{k}\cdot\mathbf{u}_j(0))(\mathbf{k}\cdot\mathbf{u}_j(t))\rangle\Big).
    $$

    Consequently, whenever $\langle(\mathbf{k}\cdot\mathbf{u}_j(0))(\mathbf{k}\cdot\mathbf{u}_j(t))\rangle \to 0$ as $t \to \infty$ (as in the infinite-crystal limit with absolutely continuous phonon spectrum), the weight of the recoil-free line is $f = \lim_{t\to\infty}C_j(t) = \exp(-\langle(\mathbf{k}\cdot\mathbf{u}_j)^2\rangle)$.

4. (Lipkin sum rule.) Let $\mu_j$ be the probability measure on $\mathbb{R}$ with $C_j(t) = \int e^{i\omega t}\,d\mu_j(\omega)$, the energy-transfer spectrum for momentum transfer $\hbar\mathbf{k}$ to atom $j$. Then

$$
\int_{\mathbb{R}}\hbar\omega\,d\mu_j(\omega) = \frac{\hbar^2\lvert\mathbf{k}\rvert^2}{2M_j},
$$

the free-atom recoil energy.

## Context

The Debye–Waller factor governs the temperature dependence of X-ray, electron and neutron diffraction intensities and is used to extract mean-square atomic displacements from crystal structures. The Lamb–Mössbauer fraction explains recoil-free nuclear resonance absorption, the basis of Mössbauer spectroscopy in chemistry and materials science.

## Depends on

None.

## Proof depends on

None.

## Expansion

Diagonalize $H$ into independent normal-mode oscillators; $B$ is then a real linear combination of creation and annihilation operators, the Gibbs state is a product of Gaussian (quasi-free) states, and the identity reduces to the one-mode computation $\langle e^{\alpha a + \bar\alpha' a^{\dagger}}\rangle$ via the Baker–Campbell–Hausdorff formula and the Bose–Einstein generating function. Part 3 follows from $e^{X}e^{Y} = e^{X + Y + [X,Y]/2}$ for operators with scalar commutator, applied to $X = -i\mathbf{k}\cdot\mathbf{u}_j(0)$ and $Y = i\mathbf{k}\cdot\mathbf{u}_j(t)$, together with part 1. Part 4 uses $[H, e^{i\mathbf{k}\cdot\mathbf{u}_j}] = e^{i\mathbf{k}\cdot\mathbf{u}_j}\big(\frac{\hbar^2\lvert\mathbf{k}\rvert^2}{2M_j} + \frac{\hbar}{M_j}\mathbf{k}\cdot\mathbf{p}_j\big)$ and $\langle\mathbf{p}_j\rangle = 0$ by stationarity and time-reversal invariance of the Gibbs state. Prerequisites include normal-mode decomposition of quadratic Hamiltonians, Gaussian thermal states, the BCH formula for canonical commutation relations, and trace-class control of $e^{-\beta H}$.

## Sources

- [W. E. Lamb, Capture of neutrons by atoms in a crystal, Phys. Rev. 55 (1939) 190–197](https://doi.org/10.1103/PhysRev.55.190)
- [H. J. Lipkin, Some simple features of the Mössbauer effect, Ann. Phys. (N.Y.) 9 (1960) 332–339](https://doi.org/10.1016/0003-4916%2860%2990036-1)
