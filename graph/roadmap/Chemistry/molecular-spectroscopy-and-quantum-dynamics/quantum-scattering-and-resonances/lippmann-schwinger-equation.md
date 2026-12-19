# Lippmann-Schwinger Scattering-State Theorem

For a short-range potential in three dimensions, each scattering state is the unique bounded solution of the Lippmann-Schwinger integral equation, it has the outgoing-wave asymptotics of the Schroedinger equation, and the scattering amplitude is a single matrix element of the potential.

Let $H_0=-\frac{\hbar^2}{2m}\Delta$ on $L^2(\mathbb{R}^3)$ with mass $m>0$, and let $V:\mathbb{R}^3\to\mathbb{R}$ be bounded and locally Hoelder continuous with $|V(x)|\le C(1+|x|)^{-3-\epsilon}$ for some constants $C>0$ and $\epsilon>0$. Put $H=H_0+V$. For $k\in\mathbb{R}^3\setminus\{0\}$ let $E=\hbar^2|k|^2/(2m)>0$, let $\phi_k(x)=e^{ik\cdot x}$, and let the outgoing and incoming free Green's functions be

$$
G_0^{\pm}(E;x,y)=-\frac{m}{2\pi\hbar^2}\,\frac{e^{\pm i|k||x-y|}}{|x-y|}, \qquad x\neq y,
$$

the integral kernels of the boundary values $(E-H_0\pm i0)^{-1}$.

Then the following hold.

1. For each sign the integral equation

    $$
    \psi_k^{\pm}(x)=\phi_k(x)+\int_{\mathbb{R}^3}G_0^{\pm}(E;x,y)\,V(y)\,\psi_k^{\pm}(y)\,dy
    $$

    has exactly one solution in the space of bounded continuous functions on $\mathbb{R}^3$.

2. The solution $\psi_k^{+}$ is a twice differentiable solution of $H\psi=E\psi$, and as $r=|x|\to\infty$ with $\hat{x}=x/r$,

    $$
    \psi_k^{+}(x)=e^{ik\cdot x}+f(k',k)\,\frac{e^{i|k|r}}{r}+o(r^{-1}), \qquad k'=|k|\hat{x},
    $$

    where the scattering amplitude is

    $$
    f(k',k)=-\frac{m}{2\pi\hbar^2}\int_{\mathbb{R}^3}e^{-ik'\cdot y}\,V(y)\,\psi_k^{+}(y)\,dy .
    $$

3. The wave operators $W_{\pm}=\operatorname{s-lim}_{t\to\mp\infty}e^{iHt/\hbar}e^{-iH_0t/\hbar}$ exist, are isometric, and are asymptotically complete: $\operatorname{Ran}W_{+}=\operatorname{Ran}W_{-}=\mathcal{H}_{ac}(H)$, the singular continuous spectrum of $H$ is empty, and $H$ has no positive eigenvalues.

## Context

The Lippmann-Schwinger equation turns the scattering boundary-value problem into a Fredholm integral equation and is the starting point of the Born series, the T-matrix and most computational methods for atomic and molecular collisions.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write the equation as $\psi=\phi_k+G_0^{\pm}V\psi$ on bounded continuous functions; under the decay hypothesis $G_0^{\pm}V$ is a compact operator there, so the Fredholm alternative reduces existence to uniqueness. A bounded solution of the homogeneous equation is a solution of $H\psi=E\psi$ with purely outgoing asymptotics, and a flux (Wronskian) identity shows it decays fast enough to be square integrable, so Kato's theorem on the absence of positive eigenvalues forces it to vanish. Differentiating under the integral and expanding $|x-y|=r-\hat{x}\cdot y+O(r^{-1})$ give the Schroedinger equation and the amplitude formula. Completeness follows from the limiting absorption principle in weighted spaces (Agmon) or from Enss's time-dependent method. Prerequisites are the Hoelder-space mapping properties of the free resolvent, Kato's positive-eigenvalue theorem, and the limiting absorption principle.

## Sources

- B. A. Lippmann, J. Schwinger, Variational Principles for Scattering Processes. I, Phys. Rev. 79, 469-480 (1950): [doi:10.1103/PhysRev.79.469](https://doi.org/10.1103/PhysRev.79.469)
- R. G. Newton, Scattering Theory of Waves and Particles, 2nd ed., Springer (1982), Ch. 7: [doi:10.1007/978-3-642-88128-2](https://doi.org/10.1007/978-3-642-88128-2)
