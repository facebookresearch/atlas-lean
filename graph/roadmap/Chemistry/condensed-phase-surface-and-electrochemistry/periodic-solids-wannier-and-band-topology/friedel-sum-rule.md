# Friedel Sum Rule for Impurity Screening Charge

For a short-range spherically symmetric impurity potential in a free-electron gas, the number of electrons per spin displaced below energy E equals one over pi times the sum of the scattering phase shifts at E, weighted by the angular-momentum degeneracies.

Work in units with $\hbar^2/2m = 1$. Let $H_0 = -\Delta$ on $L^2(\mathbb{R}^3)$ and $H = H_0 + V$, where $V(\mathbf{r}) = v(\lvert\mathbf{r}\rvert)$ is real, bounded, spherically symmetric and supported in a ball $\{\lvert\mathbf{r}\rvert \le R\}$. For $E = k^2 > 0$ and $l = 0, 1, 2, \dots$ let $\delta_l(E)$ be the partial-wave scattering phase shifts, chosen continuous in $E \in (0,\infty)$ and normalized by $\delta_l(E) \to 0$ as $E \to \infty$, so that for $r > R$ the solution $u_l$ of $-u'' + \big(\frac{l(l+1)}{r^2} + v(r)\big)u = Eu$ with $u_l(r) = O(r^{l+1})$ at $r = 0$ is a nonzero multiple of $kr\big(\cos\delta_l\, j_l(kr) - \sin\delta_l\, y_l(kr)\big)$, with $j_l, y_l$ the spherical Bessel functions; asymptotically $u_l(r) \propto \sin(kr - l\pi/2 + \delta_l(E))$.

Let $\xi(E)$ be the Krein spectral shift function of the pair $(H, H_0)$, normalized by $\xi(E) = 0$ for $E < \inf\sigma(H)$, so that $\operatorname{Tr}\big(f(H) - f(H_0)\big) = \int_{\mathbb{R}} \xi(E)\,f'(E)\,dE$ for all $f \in C_c^{\infty}(\mathbb{R})$. Define the displaced number of states per spin below energy $E$ as $\Delta N(E) = -\xi(E)$; for $E < 0$ this is the number of eigenvalues of $H$ in $(-\infty, E]$.

Then for every $E > 0$ the series below converges absolutely and

$$
\Delta N(E) = \frac{1}{\pi}\sum_{l=0}^{\infty}(2l+1)\,\delta_l(E).
$$

Consequently, for an impurity of excess valence $Z$ in a metal of spin-$\tfrac12$ electrons with Fermi energy $E_F > 0$, the Friedel neutrality condition that the displaced electrons exactly screen the impurity, $2\Delta N(E_F) = Z$, is equivalent to

$$
\frac{2}{\pi}\sum_{l=0}^{\infty}(2l+1)\,\delta_l(E_F) = Z .
$$

## Context

The Friedel sum rule links a thermodynamic quantity, the screening charge of a dopant or substitutional atom in a metal, to scattering data at the Fermi level. It underlies the theory of dilute alloys, residual resistivity, virtual bound states and the Anderson impurity model; Langer and Ambegaokar extended it to interacting electrons.

## Depends on

None.

## Proof depends on

None.

## Expansion

For compactly supported bounded $V$ the spectral shift function exists and the Birman–Krein formula gives $\det S(E) = e^{-2\pi i\xi(E)}$ for the on-shell scattering matrix $S(E)$. Spherical symmetry diagonalizes $S(E)$ in the angular-momentum basis with eigenvalue $e^{2i\delta_l(E)}$ of multiplicity $2l+1$, so $\Delta N(E) - \frac{1}{\pi}\sum_l(2l+1)\delta_l(E)$ is integer-valued; absolute convergence of the sum uses Born-series bounds showing that $\delta_l(E)$ decays faster than geometrically in $l$ once $l \gg kR$. Both sides are continuous in $E > 0$, and the integer constant vanishes because both have the same first-order Born asymptotics $-\frac{\sqrt{E}}{4\pi^2}\int V$ as $E \to \infty$. Prerequisites include the Krein spectral shift and Birman–Krein formula for trace-class-type perturbations, the partial-wave decomposition of the scattering matrix, high-angular-momentum phase-shift bounds, and high-energy Born asymptotics.

## Sources

- [J. Friedel, Metallic alloys, Il Nuovo Cimento 7 (Suppl. 2) (1958) 287–311](https://doi.org/10.1007/BF02751483)
- [J. S. Langer, V. Ambegaokar, Friedel sum rule for a system of interacting electrons, Phys. Rev. 121 (1961) 1090–1092](https://doi.org/10.1103/PhysRev.121.1090)
