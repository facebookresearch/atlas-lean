# Berry-Tabor Trace Formula for Integrable Systems

For an integrable system quantized by the Einstein-Brillouin-Keller rule, Poisson summation writes the level density as a smooth Weyl term plus oscillatory contributions from resonant tori labelled by integer winding vectors, with amplitudes fixed by the curvature of the energy surface in action space.

**Setting.** Let $d\ge2$, $\hbar>0$, let $D\subset\mathbb{R}^d$ be open, and let $\mathcal{E}\in C^\infty(D;\mathbb{R})$ be the Hamiltonian in action variables $I\in D$, with frequency vector $\omega(I)=\nabla\mathcal{E}(I)\neq0$. Fix an energy $E$ such that the energy surface $\Sigma_E=\{I\in D:\mathcal{E}(I)=E\}$ is a compact hypersurface contained in $D$ whose Gaussian curvature $K$, computed with respect to the Euclidean structure of action space, does not vanish. Let $\mu\in\mathbb{Z}^d$ be the vector of Maslov indices of the basic cycles, and define the EBK level density, as a distribution in $E$ near energies whose shells lie in $D$,

$$
\rho_{\mathrm{EBK}}(E)=\sum_{n\in\mathbb{Z}^d:\ \hbar(n+\mu/4)\in D}\delta\Bigl(E-\mathcal{E}\bigl(\hbar(n+\tfrac{\mu}{4})\bigr)\Bigr).
$$

**Statement.** (i) Poisson summation gives, as distributions in $E$ when tested against functions supported where all relevant shells lie in $D$,

$$
\rho_{\mathrm{EBK}}(E)=\sum_{M\in\mathbb{Z}^d}\hbar^{-d}\int_D\delta\bigl(E-\mathcal{E}(I)\bigr)\,e^{2\pi iM\cdot(I/\hbar-\mu/4)}\,dI .
$$

(ii) The term $M=0$ is the Weyl term $\bar\rho(E)=\hbar^{-d}\int_{\Sigma_E}d\sigma/|\nabla\mathcal{E}|$. (iii) For $M\neq0$, the phase is stationary on $\Sigma_E$ exactly at the resonant tori $I_M$ where the normal $\omega(I_M)$ is parallel to $M$; these are the tori filled with periodic orbits winding $M_k$ times around the $k$-th cycle, with action $S_M=2\pi M\cdot I_M$ and period $T_M$ given by $\omega(I_M)T_M=2\pi M$. If each such point is nondegenerate, which holds since $K\neq0$, the pair of terms $\pm M$ contributes, as $\hbar\to0$,

$$
\frac{2}{\hbar^{(d+1)/2}\,|M|^{(d-1)/2}\,|K(I_M)|^{1/2}\,|\omega(I_M)|}\cos\Bigl(\frac{S_M}{\hbar}-\frac{\pi}{2}M\cdot\mu+\frac{\pi}{4}\beta_M\Bigr)\bigl(1+O(\hbar)\bigr),
$$

summed over the stationary tori $I_M$, where $\beta_M\in\mathbb{Z}$ is the signature of the second fundamental form of $\Sigma_E$ at $I_M$ with respect to the direction of $M$. The oscillations of the level density of an integrable system are therefore governed by families of periodic orbits on rational tori.

## Context

The Berry-Tabor formula is the integrable counterpart of the Gutzwiller trace formula and underlies the semiclassical analysis of level clustering and Poisson level statistics in regular vibrational and rotational spectra of molecules.

## Depends on

- [Einstein-Brillouin-Keller Torus Quantization Theorem](ebk-torus-quantization-maslov.md)

## Proof depends on

- [Einstein-Brillouin-Keller Torus Quantization Theorem](ebk-torus-quantization-maslov.md)

## Expansion

Part (i) is the Poisson summation formula $\sum_nf(n)=\sum_M\hat f(2\pi M)$ applied to $f(n)=\delta(E-\mathcal{E}(\hbar(n+\mu/4)))$ tested against a smooth function of $E$, followed by the change of variables $I=\hbar(n+\mu/4)$. Writing the integral over $D$ with the coarea formula as an integral over $\Sigma_E$ against $d\sigma/|\nabla\mathcal{E}|$, part (iii) is stationary phase for the linear phase $2\pi M\cdot I/\hbar$ restricted to the hypersurface $\Sigma_E$, with large parameter $2\pi|M|/\hbar$ in dimension $d-1$; the Hessian determinant is $(2\pi|M|/\hbar)^{d-1}K(I_M)$ up to sign, which produces the stated amplitude and the curvature signature phase. Prerequisites include Poisson summation for tempered distributions, the coarea formula, stationary phase on hypersurfaces with curvature, and the identification of resonant tori with periodic-orbit families; the sum over $M$ converges only in a distributional or smoothed sense.

## Sources

- [M. V. Berry, M. Tabor, Closed orbits and the regular bound spectrum, Proc. R. Soc. Lond. A 349, 101-123 (1976)](https://doi.org/10.1098/rspa.1976.0062)
