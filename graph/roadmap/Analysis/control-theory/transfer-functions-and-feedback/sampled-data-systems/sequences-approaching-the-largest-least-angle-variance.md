# Probability measures on the circle approach least mean squared circular distance $\pi^2/3$ exactly when they converge weakly to the uniform measure

For Borel probability measures $\mu$ on $\mathbb T=\mathbb R/2\pi\mathbb Z$ let $\Phi_\mu$ and $m(\mu)=\min\Phi_\mu$ be as in [Averaging the mean squared circular distance of a probability measure on the circle over all centers gives $\pi^2/3$](average-circular-variance-over-centers.md).

**Theorem.** For a sequence $(\mu_n)$ of Borel probability measures on $\mathbb T$, $m(\mu_n)\to\pi^2/3$ exactly when $\int h\,d\mu_n\to\frac1{2\pi}\int_0^{2\pi}h(\theta)\,d\theta$ for every continuous $h:\mathbb T\to\mathbb C$. Applied to the angle laws $\mu_{f_n}$ of unit vectors for a unitary, this is the criterion for $\min\Phi_{f_n}\to\pi^2/3$.

## Depends on

- [Averaging the mean squared circular distance of a probability measure on the circle over all centers gives $\pi^2/3$](average-circular-variance-over-centers.md), for $\Phi_\mu$, $m(\mu)$ and the bound $m(\mu)\le\pi^2/3$.

## Proof depends on

- [The Fourier coefficients of a probability measure on the circle are bounded by its deficit of least mean squared circular distance below $\pi^2/3$](fourier-coefficients-bounded-by-the-circular-variance-deficit.md), for $\widehat{\mu_n}(k)\to0$ for each $k\neq0$ when $m(\mu_n)\to\pi^2/3$.
- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../../../harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md): trigonometric polynomials are uniformly dense in the continuous functions on $\mathbb T$, and the $\mu_n$ are probability measures.
- [On a compact space an equicontinuous family converges uniformly if and only if it converges pointwise](../../../../Topology/uniform-spaces/pointwise-and-uniform-convergence-of-equicontinuous-families/equicontinuous-family-converges-uniformly-iff-pointwise.md), on the compact circle: the functions $\Phi_{\mu_n}$ are $2\pi$-Lipschitz, hence equicontinuous, so pointwise convergence to $\pi^2/3$ is uniform.

## Expansion

- Formalize the theorem.

## Sources

- Derived here.
