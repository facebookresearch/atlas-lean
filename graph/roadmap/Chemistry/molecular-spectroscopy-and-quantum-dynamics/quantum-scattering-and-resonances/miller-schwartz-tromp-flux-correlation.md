# Miller-Schwartz-Tromp Flux Correlation Rate Theorem

The exact quantum thermal rate constant equals the time integral of the symmetrized flux-flux autocorrelation function, equivalently the long-time limit of the flux-side correlation function, for any dividing surface separating reactants from products.

Let $H$ be a self-adjoint Hamiltonian for a reactive system with exactly two arrangements, reactants and products, with asymptotically complete wave operators and purely absolutely continuous spectrum (no bound states). Let $s$ be a real smooth function on configuration space with $s\to-\infty$ in the reactant asymptotic region and $s\to+\infty$ in the product region, let $h=\Theta(s)$ be the Heaviside projection onto the product side, and let $F=\frac{i}{\hbar}[H,h]$ be the flux operator. For $E$ in the spectrum let $N(E)=\sum_{n,m}|S_{mn}(E)|^2$ be the cumulative reaction probability, summed over open reactant states $n$ and product states $m$. For inverse temperature $\beta>0$, let $Q_r(T)$ be the reactant partition function per unit volume and define the thermal rate constant by

$$
k(T)\,Q_r(T)=\frac{1}{2\pi\hbar}\int_{-\infty}^{\infty}e^{-\beta E}\,N(E)\,dE .
$$

With complex time $t_c=t-i\beta\hbar/2$, define the symmetrized flux-flux and flux-side correlation functions

$$
C_{ff}(t)=\operatorname{tr}\left[F\,e^{iHt_c^{*}/\hbar}\,F\,e^{-iHt_c/\hbar}\right], \qquad C_{fs}(t)=\operatorname{tr}\left[F\,e^{iHt_c^{*}/\hbar}\,h\,e^{-iHt_c/\hbar}\right].
$$

Assume that $e^{-\beta H/4}Fe^{-\beta H/4}$ is Hilbert-Schmidt and $e^{-\beta H/2}Fe^{-\beta H/2}$ is trace class, so that $C_{ff}(t)$ and $C_{fs}(t)=\operatorname{tr}\big[e^{-iHt/\hbar}\,e^{-\beta H/2}Fe^{-\beta H/2}\,e^{iHt/\hbar}\,h\big]$ are finite for every $t$ ($h$ being bounded), and that $C_{ff}$ is integrable on $\mathbb{R}$. Then:

1. $N(E)=\frac12(2\pi\hbar)^2\operatorname{tr}\left[F\,\delta(E-H)\,F\,\delta(E-H)\right]$ for almost every $E$, and this expression does not depend on the choice of $s$.

2. $C_{ff}$ is real and even, $C_{fs}(0)=0$, and $\frac{d}{dt}C_{fs}(t)=C_{ff}(t)$.

3. The rate constant is

$$
k(T)\,Q_r(T)=\int_0^{\infty}C_{ff}(t)\,dt=\lim_{t\to\infty}C_{fs}(t),
$$

independently of the dividing surface.

## Context

The flux-correlation formulas express exact quantum reaction rates without solving the full scattering problem and underlie modern quantum transition-state theory, multiconfiguration time-dependent Hartree rate calculations and ring-polymer approximations.

## Depends on

None.

## Proof depends on

None.

## Expansion

Inserting spectral resolutions gives $C_{ff}(t)=\iint e^{-\beta(E+E')/2}e^{i(E-E')t/\hbar}\operatorname{tr}[F\delta(E-H)F\delta(E'-H)]\,dE\,dE'$, so $\int_{-\infty}^{\infty}C_{ff}\,dt=2\pi\hbar\int e^{-\beta E}\operatorname{tr}[F\delta(E-H)F\delta(E-H)]\,dE$, which with Part 1 and evenness gives the first equality. Part 1 itself follows by expressing $F$ through the asymptotic product-side flux and the scattering states $\psi_n^{+}$, using $\langle\psi_n^{+},F\psi_{n'}^{+}\rangle$ on shell equal to the product flux, which by unitarity of $S$ and conservation of probability current does not depend on $s$. Part 2 uses cyclicity of the trace, $[e^{-\beta H/2},e^{iHt/\hbar}]=0$, and the transposition symmetry of real-kernel operators, under which $F$ is antisymmetric. Prerequisites are the trace-class calculus for these unbounded products, the flux theorem identifying on-shell flux matrix elements with reactive S-matrix elements, and the spectral representation of the trace.

## Sources

- W. H. Miller, S. D. Schwartz, J. W. Tromp, Quantum mechanical rate constants for bimolecular reactions, J. Chem. Phys. 79, 4889-4898 (1983): [doi:10.1063/1.445581](https://doi.org/10.1063/1.445581)
