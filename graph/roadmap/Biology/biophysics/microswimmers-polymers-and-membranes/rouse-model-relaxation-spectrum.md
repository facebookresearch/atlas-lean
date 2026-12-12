# Rouse bead-spring relaxation spectrum

In the Rouse bead-spring chain without hydrodynamic interaction, an orthonormal change of coordinates decouples the dynamics into normal modes driven by independent noises, with relaxation times scaling as $N^2/p^2$; the centre of mass diffuses with coefficient $k_BT/(N\zeta)$.

Let $N\ge2$ beads with positions $\mathbf{R}_1,\dots,\mathbf{R}_N$ be joined by Gaussian springs of stiffness $k=3k_BT/b^2$ ($b>0$, $T>0$), each bead having friction $\zeta>0$ and independent white noise of intensity $2\zeta k_BT$ per coordinate, with free ends, no hydrodynamic or excluded-volume interactions, and initial data independent of the noise. Let $\mathbf{X}_0,\dots,\mathbf{X}_{N-1}$ be the orthonormal discrete cosine transform of $(\mathbf{R}_n)$, so that $\mathbf{X}_0=\sqrt N\,\mathbf{R}_{\mathrm{cm}}$ with $\mathbf{R}_{\mathrm{cm}}=N^{-1}\sum_n\mathbf{R}_n$.

**Theorem (Rouse, 1953).** Under the hypotheses above each $\mathbf X_p$ obeys its own linear equation driven by its own noise, the mode noises being independent Brownian motions independent of the initial data. $\mathbf X_0$ diffuses with coefficient $k_BT/\zeta$, hence $\mathbf R_{\mathrm{cm}}$ with $D_G=k_BT/(N\zeta)$, and each $\mathbf X_p$, $p\ge1$, is an Ornstein-Uhlenbeck process with relaxation time

$$
\tau_p=\frac{\zeta}{4k\sin^2\!\bigl(p\pi/(2N)\bigr)}=\frac{\zeta b^2N^2}{3\pi^2k_BT\,p^2}\bigl(1+o(1)\bigr)\quad\text{as }N\to\infty\text{ with }p\text{ fixed}.
$$

If the initial mode coordinates are deterministic or mutually independent, the mode processes are mutually independent.

## Depends on

None.

## Proof depends on

- [Kuhn length and ideal Gaussian chain](../polymer-chain-models/kuhn-length-and-ideal-gaussian-chain.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Langevin equations of the harmonic bead-spring chain with free ends and independent thermal noises
2. Orthonormal discrete cosine transform diagonalizing the Rouse matrix, mapping independent noises to independent mode noises
3. Mode relaxation times, the centre-of-mass diffusion coefficient, and independence for deterministic or product initial data

## Sources

- [P. E. Rouse Jr., *A theory of the linear viscoelastic properties of dilute solutions of coiling polymers*, J. Chem. Phys. 21 (1953), 1272-1280](https://doi.org/10.1063/1.1699180)
