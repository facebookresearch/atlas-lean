# Weak eigenvectors and moments of negative eigenvalues on the line

Let $\gamma > 1/2$, and let $W \ge 0$ almost everywhere be a real function in $L^{\gamma + 1/2}(\mathbb R)$. On the space $H^1(\mathbb R)$ of the complex $L^2$ functions with weak derivative in $L^2$ let

$$
\langle v, u \rangle = \int_{\mathbb R} \overline v\, u, \qquad q_W(v, u) = \int_{\mathbb R} \overline{v'}\, u' - \int_{\mathbb R} W\, \overline v\, u .
$$

The last integral converges, since $\overline v u$ is integrable and bounded.

A *weak eigenvector* of $W$ at the energy $-k^2$, with $k > 0$, is a function $u \in H^1(\mathbb R)$, $u \ne 0$, with

$$
q_W(v, u) = -k^2 \langle v, u \rangle \qquad \text{for all } v \in H^1(\mathbb R) .
$$

The *moment of order $\gamma$* of the negative eigenvalues is

$$
M_\gamma(W) = \sup \sum_{i = 1}^{N} k_i^{2 \gamma} \in [0, \infty],
$$

where the supremum is taken over all finite families $u_1, \dots, u_N$, $N \ge 0$, of weak eigenvectors of $W$ that are orthonormal in $L^2(\mathbb R)$, and $-k_i^2$ is the energy of $u_i$. For $W = 0$ almost everywhere the only such family is the empty one, and $M_\gamma(W) = 0$.

The constant that belongs to this moment is

$$
C_\gamma = \left( \frac{\gamma - 1/2}{\gamma + 1/2} \right)^{\gamma - 1/2} \frac{\Gamma(\gamma + 1)}{\sqrt \pi\, \Gamma(\gamma + 3/2)} .
$$

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): here $n = k = 1$ and $p = 2$, applied to real and imaginary parts.

## Expansion

A good expansion adds pages that $q_W$ is a closed form bounded from below on $H^1(\mathbb R)$, and that $M_\gamma(W)$ is the sum of the powers $|\lambda|^\gamma$ of the negative eigenvalues of the self-adjoint operator $-d^2/dx^2 - W$ given by it, with multiplicities.

## Sources

- R. L. Frank, D. Gontier and M. Lewin, *The nonlinear Schrödinger equation for orthonormal functions II: application to Lieb–Thirring inequalities*, Comm. Math. Phys. 384 (2021), 1783–1828, <https://doi.org/10.1007/s00220-021-04039-5>, Section 1.1.3 (not read; unverified), for the constant $C_\gamma$, which is the one-bound-state constant there.

Weak eigenvectors and the moment $M_\gamma$ are defined here.
