# Hoffmann-Ostenhof Schrodinger Inequality for the Electron Density

The square root of the electron density of an N-electron eigenstate satisfies a one-electron Schrodinger inequality with the bare nuclear potential and the ionization energy, which yields explicit exponential upper bounds on the decay of the density.

Let $N \ge 2$ and $K \ge 1$ be integers, let $Z_1, \dots, Z_K > 0$, let $R_1, \dots, R_K \in \mathbb{R}^3$, put $V(x) = -\sum_{\alpha=1}^{K} Z_{\alpha} |x - R_{\alpha}|^{-1}$, and for $n \ge 1$ let

$$
H_n = \sum_{i=1}^{n} \Big( -\frac{1}{2} \Delta_{x_i} + V(x_i) \Big) + \sum_{1 \le i < j \le n} \frac{1}{|x_i - x_j|}
$$

act on $\bigwedge^n L^2(\mathbb{R}^3 \times \lbrace \uparrow, \downarrow \rbrace)$ (atomic units). Let $\Psi$ be a normalized eigenfunction of $H_N$ with eigenvalue $E^N$, let $E^{N-1} = \inf \mathrm{spec}\, H_{N-1}$, and let

$$
\rho(x) = N \sum_{\sigma_1, \dots, \sigma_N} \int |\Psi(x\sigma_1, x_2\sigma_2, \dots, x_N\sigma_N)|^2 \, dx_2 \cdots dx_N
$$

be the electron density. Then $\sqrt{\rho} \in H^1(\mathbb{R}^3)$ and, in the sense of distributions on $\mathbb{R}^3$,

$$
\Big( -\frac{1}{2} \Delta + V \Big) \sqrt{\rho} \le (E^N - E^{N-1}) \sqrt{\rho}.
$$

If moreover $\varepsilon = E^{N-1} - E^N > 0$, then for every $\eta \in (0, \varepsilon)$ there is $C_{\eta} < \infty$ with

$$
\rho(x) \le C_{\eta} \exp\big( -2 \sqrt{2(\varepsilon - \eta)}\, |x| \big) \quad \text{for all } x \in \mathbb{R}^3.
$$

## Context

The Hoffmann-Ostenhof inequality links the asymptotic decay of the electron density to the first ionization energy using only the nuclear potential. It underlies rigorous decay estimates for atomic and molecular densities and the familiar statement that the density decays like $\exp(-2\sqrt{2I}|x|)$ with $I$ the ionization energy.

## Depends on

None.

## Proof depends on

None.

## Expansion

Single out the first electron: $H_N = -\frac{1}{2}\Delta_{x_1} + V(x_1) + \sum_{j \ge 2} |x_1 - x_j|^{-1} + H_{N-1}$, where $H_{N-1}$ acts on the remaining variables. Pairing $(H_N - E^N)\Psi = 0$ with $\Psi$ in the variables $x_2, \dots, x_N$ and the spins, dropping the nonnegative repulsion term and using $H_{N-1} \ge E^{N-1}$ gives a distributional inequality for $\mathrm{Re} \sum \int \overline{\Psi} (-\frac{1}{2}\Delta_{x_1} \Psi)$, and a Kato-type convexity inequality, $\Delta \sqrt{\rho} \ge \mathrm{Re}\langle \Psi, \Delta_{x_1} \Psi \rangle_{x'} N / \sqrt{\rho}$, converts it into the stated inequality, where antisymmetry identifies the contribution of electron 1 with $\rho / N$. The decay bound follows by comparing the bounded subsolution $\sqrt{\rho}$ with $C e^{-\sqrt{2(\varepsilon - \eta)}|x|}$ outside a large ball, where $V \ge -\eta$, via the maximum principle. Prerequisites are Coulomb Hamiltonians and their form domains, partial inner products of $H^1$ functions, the Kato and Hoffmann-Ostenhof inequalities for square roots of densities, continuity and boundedness of $\rho$, and a weak maximum principle for subsolutions of $-\frac{1}{2}\Delta + c$.

## Sources

- [M. Hoffmann-Ostenhof and T. Hoffmann-Ostenhof, Schrodinger inequalities and asymptotic behavior of the electron density of atoms and molecules, Phys. Rev. A 16 (1977) 1782-1785](https://doi.org/10.1103/PhysRevA.16.1782)
