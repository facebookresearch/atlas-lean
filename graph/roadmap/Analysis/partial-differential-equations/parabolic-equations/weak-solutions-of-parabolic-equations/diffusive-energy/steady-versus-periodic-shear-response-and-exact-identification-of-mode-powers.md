# Steady versus periodic shear response and exact identification of mode powers

Fix a known $\kappa>0$ and a smooth real mean-zero shear $v$ on $\mathbb R/2\pi\mathbb Z$. For $\Omega\ge0$ consider the cylinder equation

$$
\partial_t u+v(y)\cos(\Omega t)\partial_x u=\kappa(\partial_x^2u+\partial_y^2u).
$$

Use any [weak probability solution](a-modal-variance-identity-for-periodically-driven-cylinder-diffusion.md) on $\mathbb R_x\times(\mathbb R/2\pi\mathbb Z)_y$ that is narrowly continuous and has bounded longitudinal second moment on every compact time interval. Start from any longitudinal probability law of finite variance $V_0$, independent of the uniform angle. Write $V(t)$ for the longitudinal variance at time $t$. Set

$$
v_j=\frac1{2\pi}\int_0^{2\pi}v(y)e^{-ijy}\,dy\quad(j\in\mathbb Z),\qquad
a_n=\kappa n^2,\qquad S_n=|v_n|^2+|v_{-n}|^2\quad(n\ge1).
$$

For every such solution the effective diffusivity $D(\Omega)=\lim_{t\to\infty}(V(t)-V_0)/(2t)$ exists. At each positive frequency,

$$
D(\Omega)=\kappa+\frac12\sum_{n\ge1}\frac{S_na_n}{a_n^2+\Omega^2}.
$$

The following bound holds for every $t\ge0$ at fixed $\Omega>0$:

$$
|V(t)-V_0-2tD(\Omega)|\le
\sum_{n\ge1}\frac{S_n}{a_n^2+\Omega^2}\left(\frac{a_n}{2\Omega}+3\right).
$$

For steady forcing,

$$
D(0)-\kappa=\sum_{n\ge1}\frac{S_n}{a_n}
=2\lim_{\Omega\downarrow0}\bigl(D(\Omega)-\kappa\bigr).
$$

Hence $D$ is discontinuous at zero for every nonzero shear. For $v\equiv0$ it equals $\kappa$ at all frequencies.

For two such shears with the same $\kappa$, equality of their responses at any sequence of distinct positive frequencies tending to zero implies equality of every $S_n$. Conversely, identical powers give identical responses at all frequencies, including zero. Exact samples thus determine the powers but not the phases. This makes no claim of stability for noisy samples.

## Depends on

- [A modal variance identity for periodically driven cylinder diffusion](a-modal-variance-identity-for-periodically-driven-cylinder-diffusion.md): the weak equation, solution class and variance formula.
- [Parseval's identity on the circle](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): use counting measure for the positive-frequency limit.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md)
- [Locally uniform limits of holomorphic functions are holomorphic](../../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md)
- [Identity theorem for agreement on a sequence](../../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/identity-theorem-for-agreement-on-a-sequence.md)
- [Residue at a simple pole as a limit](../../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residues/residue-at-a-simple-pole.md): only for modes with nonzero power.

## Expansion

- Evaluate the time integrals separately for steady and periodic forcing.
- Continue the doubled positive-frequency enhancement in $z=\Omega^2$ and recover $S_j a_j$ at $-a_j^2$, including the removable case $S_j=0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=219), University of Toronto APM346, snapshot of 7 June 2021, §6.1.1, (6.1.4) and (6.1.6), printed pp. 209–210 (not read; unverified), for the heat equation and separated modes; §6.1.3(c), printed p. 212 (not read; unverified), for periodic boundary conditions.
- The main result is derived here.
