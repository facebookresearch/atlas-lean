# Friedel Long-Range Density Oscillations

In linear response, a smooth short-range impurity potential in a three-dimensional free-electron gas induces a density perturbation that oscillates as the cosine of twice the Fermi wavevector times the distance and decays as the inverse cube of the distance.

Use the notation of the Lindhard page: spin-$\tfrac12$ free electrons of mass $m$ in $\mathbb{R}^3$ at zero temperature with Fermi wavevector $k_F > 0$, density of states at the Fermi level $N_F = mk_F/(\pi^2\hbar^2)$, and static Lindhard response $\chi_0(q) = \chi_0(q,0) = -N_F\,F(q/2k_F)$. Let $V$ be a real radial Schwartz function on $\mathbb{R}^3$ (the impurity potential energy felt by an electron), with Fourier transform $\hat V(\mathbf{q}) = \int_{\mathbb{R}^3}V(\mathbf{r})e^{-i\mathbf{q}\cdot\mathbf{r}}\,d^3r$, which depends only on $q = \lvert\mathbf{q}\rvert$. The first-order (linear-response) induced electron density $\delta n$ is the function defined by

$$
\widehat{\delta n}(\mathbf{q}) = \chi_0(q)\,\hat V(q), \qquad \delta n(\mathbf{r}) = \int_{\mathbb{R}^3}\chi_0(q)\,\hat V(q)\,e^{i\mathbf{q}\cdot\mathbf{r}}\,\frac{d^3q}{(2\pi)^3}.
$$

Then, as $r = \lvert\mathbf{r}\rvert \to \infty$,

$$
\delta n(\mathbf{r}) = \frac{mk_F\,\hat V(2k_F)}{4\pi^3\hbar^2}\,\frac{\cos(2k_Fr)}{r^3} + O(r^{-4}).
$$

In particular, if $\hat V(2k_F) \ne 0$, the induced density changes sign infinitely often and decays exactly as $r^{-3}$, much more slowly than the exponential decay predicted by Thomas–Fermi screening.

## Context

Friedel oscillations around impurities, adsorbates and surfaces are observed directly by scanning tunneling microscopy and govern substrate-mediated interactions between adsorbed atoms and molecules and the RKKY coupling of magnetic impurities. Beyond linear response, Friedel expressed the amplitude and phase through the Fermi-level scattering phase shifts, with the same $\cos(2k_Fr)/r^3$ law in three dimensions and $r^{-d}$ decay in dimension $d$.

## Depends on

- [Lindhard Dielectric Function of the Homogeneous Electron Gas](lindhard-dielectric-function.md)

## Proof depends on

- [Lindhard Dielectric Function of the Homogeneous Electron Gas](lindhard-dielectric-function.md)

## Expansion

For radial functions, $\delta n(r) = \frac{1}{2\pi^2r}\int_0^{\infty}h(q)\sin(qr)\,dq$ with $h(q) = q\,\chi_0(q)\hat V(q)$. The function $h$ is smooth on $[0,\infty)$ away from $q_0 = 2k_F$, rapidly decreasing, and extends to an odd smooth function near $q = 0$ because $F$ and $\hat V$ are even and smooth there, so the endpoint contributes only $O(r^{-\infty})$. Near $q_0$, the expansion of the Lindhard function gives $h(q) = -\frac{N_F\hat V(q_0)}{2}(q - q_0)\ln\lvert q - q_0\rvert + (\text{smooth}) + O\big((q-q_0)^2\ln\lvert q - q_0\rvert\big)$. Using the distributional Fourier transform $\int t\ln\lvert t\rvert\,e^{irt}dt = -i\pi/r^2$ for $r > 0$, localized by a smooth cutoff, the singular term contributes $\frac{\pi N_F\hat V(q_0)}{2r^2}\cos(q_0r)$ to the integral and the next term contributes $O(r^{-3})$. Dividing by $2\pi^2r$ gives the result. Prerequisites include radial Fourier inversion, asymptotics of oscillatory integrals with $t^k\ln\lvert t\rvert$ singularities, and the local expansion of $F$ at $x = 1$.

## Sources

- [J. Friedel, Metallic alloys, Il Nuovo Cimento 7 (Suppl. 2) (1958) 287–311](https://doi.org/10.1007/BF02751483)
- [G. F. Giuliani, G. Vignale, Quantum Theory of the Electron Liquid, Cambridge University Press (2005), Sec. 4.4.3](https://doi.org/10.1017/CBO9780511619915)
