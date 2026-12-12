# Gaussian masses of the fibers of an integer projection

The projection proof reduces the probability of an image point to the Gaussian mass of a translate of the integer kernel. Expand this step into the lattice Poisson summation identity for translated Gaussians and the resulting upper and lower bounds for a translated mass. Work in the real span of the kernel lattice $L$, take the shift in that span, and track the dependence on $0<\delta<1$ at widths $s\ge\eta_\delta(L)$. The bounds must compare the shifted mass with the mass of $L$ itself, not just bound one of them in isolation.

## Depends on

- [Gaussian function, Gaussian mass and discrete Gaussian on a lattice](../../lattice-gaussians-and-smoothing-parameter/discrete-gaussian-on-a-lattice.md)
- [Smoothing parameter of a lattice](../../lattice-gaussians-and-smoothing-parameter/smoothing-parameter.md)
- [Dual lattice](../../lattice-gaussians-and-smoothing-parameter/dual-lattice.md)

## Proof depends on

- [Shifted lattice Gaussian mass is maximized at the origin](../../lattice-gaussians-and-smoothing-parameter/shifted-gaussian-mass-maximized-at-origin.md)

## Sources

- D. Micciancio, [“On the Hardness of Learning With Errors with Binary Secrets,”](https://doi.org/10.4086/toc.2018.v014a013) *Theory of Computing* 14(13), 2018, §2.2, Lemmas 2.3 and 2.6 (the kernel coset in the proof).
- D. Micciancio and O. Regev, [“Worst-Case to Average-Case Reductions Based on Gaussian Measures,”](https://doi.org/10.1137/S0097539705447360) *SIAM Journal on Computing* 37(1), 2007, Lemmas 2.8–2.9 and the proof of Lemma 4.4.
- A. Gupte, N. Vafa and V. Vaikuntanathan, “Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures,” [FOCS 2022](https://doi.org/10.1109/FOCS54457.2022.00112); numbering from the [full version, arXiv:2204.02550v3](https://arxiv.org/abs/2204.02550v3), §3.1, Lemma 5.
