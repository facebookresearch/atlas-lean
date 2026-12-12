# Breit-Wigner Isolated Resonance Formula

A unitary symmetric S-matrix with constant background phases and one simple pole at $E_r-i\Gamma/2$ must have rank-one residue built from partial widths summing to $\Gamma$; it yields Lorentzian channel-to-channel cross sections, and its eigenphase sum rises by exactly $\pi$.

Fix $N\ge1$ channels, real constants $\delta_1,\dots,\delta_N$, $E_r\in\mathbb{R}$ and $\Gamma>0$, and let $D=\operatorname{diag}(e^{i\delta_c})$. Consider matrix functions of the form

$$
S(E)=D\left(1+\frac{A}{E-E_r+i\Gamma/2}\right)D, \qquad E\in\mathbb{R},
$$

with $A$ a constant complex $N\times N$ matrix of rank one.

1. $S(E)$ is unitary and symmetric for every real $E$ if and only if $A=-i\gamma\gamma^{T}$ for a real vector $\gamma=(\gamma_c)$ with $\sum_c\gamma_c^2=\Gamma$. Writing $\Gamma_c=\gamma_c^2\ge0$ (partial widths), this is

    $$
    S_{ab}(E)=e^{i(\delta_a+\delta_b)}\left(\delta_{ab}-\frac{i\,\Gamma_a^{1/2}\Gamma_b^{1/2}\,\operatorname{sgn}(\gamma_a\gamma_b)}{E-E_r+i\Gamma/2}\right), \qquad \sum_c\Gamma_c=\Gamma .
    $$

2. For $a\neq b$, $|S_{ab}(E)|^2=\Gamma_a\Gamma_b/((E-E_r)^2+\Gamma^2/4)$. Hence, if these channels carry spinless fragments in partial wave $l$ with incident wavenumber $k_a>0$, the partial-wave cross section is

    $$
    \sigma_l(a\to b;E)=\frac{\pi}{k_a^2}(2l+1)\,\frac{\Gamma_a\Gamma_b}{(E-E_r)^2+\Gamma^2/4};
    $$

    with internal spins $s_1,s_2$ and conserved total angular momentum $J$, the factor $2l+1$ is replaced by $(2J+1)/((2s_1+1)(2s_2+1))$.

3. $\det S(E)=e^{2i\sum_c\delta_c}\,(E-E_r-i\Gamma/2)/(E-E_r+i\Gamma/2)$, so a continuous choice of the eigenphase sum increases by exactly $\pi$ as $E$ runs from $-\infty$ to $\infty$, half of it within $|E-E_r|\le\Gamma/2$.

## Context

The Breit-Wigner formula is the standard description of isolated resonances in molecular predissociation, unimolecular decay and reactive scattering, linking the observed Lorentzian peak to the lifetime $\hbar/\Gamma$ and the branching ratios $\Gamma_b/\Gamma$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Multiplying the unitarity condition by $(E-z)(E-\bar{z})$ with $z=E_r-i\Gamma/2$ gives a polynomial identity in $E$; its coefficients force $A+A^{\dagger}=0$ and $AA^{\dagger}=A\bar{z}+A^{\dagger}z$, so $A=-iB$ with $B$ Hermitian and $B^2=\Gamma B$, i.e. $B=\Gamma$ times a rank-one orthogonal projection, $B=\gamma\gamma^{\dagger}$ with $|\gamma|^2=\Gamma$. Symmetry of $S$ makes $B$ real symmetric, so $\gamma$ can be taken real; the converse is a direct computation. Part 2 is immediate, and the cross-section formula is the partial-wave expression $\frac{\pi}{k_a^2}(2l+1)|\delta_{ab}-S_{ab}|^2$. Part 3 uses that the resonant factor has eigenvalue $(E-z)^{-1}(E-\bar{z})$ on $\gamma$ and $1$ on its orthogonal complement, and tracks the argument of $E-E_r+i\Gamma/2$. Prerequisites are only finite-dimensional linear algebra and the partial-wave cross-section formula.

## Sources

- G. Breit, E. Wigner, Capture of Slow Neutrons, Phys. Rev. 49, 519-531 (1936): [doi:10.1103/PhysRev.49.519](https://doi.org/10.1103/PhysRev.49.519)
