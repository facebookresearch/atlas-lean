# Caldeira-Leggett Master Equation Theorem

For a particle bilinearly coupled to an Ohmic harmonic bath from a factorized thermal state, the high-temperature reduced dynamics obeys the Caldeira-Leggett master equation, whose Wigner transform is the Klein-Kramers equation and whose double commutator destroys spatial coherence.

Let a particle of mass $m>0$ with Hamiltonian $H_S=\frac{p^2}{2m}+U(x)$ on $L^2(\mathbb R)$ be coupled to oscillators $(q_i,p_i)$ with masses $m_i$ and frequencies $\omega_i$ through $H_I=-x\sum_ic_iq_i+x^2\sum_i\frac{c_i^2}{2m_i\omega_i^2}$ (the second term is the counterterm). Assume the spectral density $J(\omega)=\frac{\pi}{2}\sum_i\frac{c_i^2}{m_i\omega_i}\delta(\omega-\omega_i)$ is, in the continuum limit, $J(\omega)=\eta\,\omega$ for $0<\omega<\Omega$ and $0$ for $\omega>\Omega$, with $\eta>0$, and that the initial state is $\rho(0)=\rho_S(0)\otimes e^{-\beta H_B}/Z_B$ at temperature $T=1/(k_B\beta)>0$. Put $\gamma=\eta/(2m)$ and $\lambda_{\mathrm{th}}=\hbar/\sqrt{2mk_BT}$.

**Theorem.** (i) In the regime $\hbar\Omega\ll k_BT$ and for times $t\gg\Omega^{-1}$ (formally: the Feynman-Vernon influence functional with the cutoff removed after taking $k_BT/(\hbar\Omega)\to\infty$), the reduced density matrix $\rho_S(t)=\operatorname{tr}_B\rho(t)$ satisfies

$$
\frac{d\rho_S}{dt}=-\frac{i}{\hbar}[H_S,\rho_S]-\frac{i\gamma}{\hbar}\big[x,\{p,\rho_S\}\big]-\frac{2m\gamma k_BT}{\hbar^2}\big[x,[x,\rho_S]\big].
$$

(ii) If $U$ is a polynomial of degree at most $2$, the Wigner function $W(x,p,t)$ of $\rho_S(t)$ satisfies exactly the Klein-Kramers equation

$$
\frac{\partial W}{\partial t}=-\frac{p}{m}\frac{\partial W}{\partial x}+U'(x)\frac{\partial W}{\partial p}+\frac{\eta}{m}\frac{\partial(pW)}{\partial p}+\eta k_BT\frac{\partial^2W}{\partial p^2},
$$

and for general smooth $U$ the same holds up to Moyal terms involving $\hbar^2U'''(x)$ and higher. (iii) The double-commutator term alone acts on position matrix elements as $\frac{d}{dt}\langle x|\rho_S|x'\rangle=-\gamma\big((x-x')/\lambda_{\mathrm{th}}\big)^2\langle x|\rho_S|x'\rangle$, so coherences between points a distance $\Delta x\gg\lambda_{\mathrm{th}}$ apart decay at rate $\gamma(\Delta x/\lambda_{\mathrm{th}})^2$, much faster than the momentum relaxation rate $2\gamma$. (iv) The generator in (i) is not of GKSL form, so positivity of $\rho_S$ is guaranteed only within the regime of validity of (i).

## Context

Caldeira and Leggett's equation is the standard model of quantum Brownian motion and decoherence for nuclear coordinates in a dissipative solvent, connecting quantum dynamics to classical Kramers friction and diffusion.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write $\rho_S(t)$ as a double path integral and integrate out the Gaussian bath exactly to obtain the Feynman-Vernon influence functional, whose real and imaginary kernels are the dissipation and noise kernels of $J$. For Ohmic $J$ with cutoff $\Omega$, the dissipation kernel tends to a derivative of a delta function (the counterterm cancels the frequency shift), and for $k_BT\gg\hbar\Omega$ the noise kernel tends to $2\eta k_BT\,\delta(t-t')$, making the influence functional local in time. A local action in a double path integral corresponds to a time-local generator, read off by differentiating the propagator, which yields (i). Parts (ii) and (iii) follow from the Wigner-Weyl correspondences of $[x,\cdot]$, $\{p,\cdot\}$ and the Moyal bracket, and (iv) from the GKS characterization since the dissipator has a Kossakowski matrix with a negative eigenvalue in the basis $\{x,p\}$. Prerequisites are path integrals for the reduced density matrix, the Feynman-Vernon functional for linear coupling to harmonic baths, distributional limits of the bath kernels, and the Weyl-Wigner calculus.

## Sources

- [A. O. Caldeira, A. J. Leggett, Path integral approach to quantum Brownian motion, Physica A 121, 587-616 (1983)](https://doi.org/10.1016/0378-4371%2883%2990013-4)
