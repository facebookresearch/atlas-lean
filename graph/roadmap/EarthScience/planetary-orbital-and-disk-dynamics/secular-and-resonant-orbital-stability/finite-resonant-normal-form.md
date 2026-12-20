# Finite analytic normalization modulo a resonance lattice

Let $D\subset\mathbb R^n$ be a bounded domain, $n\ge2$. Use the **open** Euclidean complex $r$-neighborhood of $D$ and the **open** angle strip of width $s$, with periods $2\pi$, denoted here by $D_r$ and $\mathbb T_s^n$. Take $r,s,\alpha>0$, an integer $K\ge2$ and a sublattice $\Lambda\subseteq\mathbb Z^n$. Suppose $H=h(I)+f(I,\varphi)$ is holomorphic there and real on real arguments. Require the divisor bound throughout the complex action domain:

$$
|k\cdot\nabla h(I)|\ge\alpha\quad
(I\in D_r,\ k\in\mathbb Z^n\setminus\Lambda,\ |k|_1\le K).
$$

Write $u_k$ for the coefficients of $u$ in the modes $e^{\mathrm i k\cdot\varphi}$, and $P_\Lambda$ for retention of just the modes in $\Lambda$. Here the norm takes the supremum **after** summing:

$$
N_{r,s}(u)=\sup_{I\in D_r}\sum_{k\in\mathbb Z^n}|u_k(I)|e^{s|k|_1},\qquad
\vartheta=\frac{2^{11}K^2}{\alpha r s}N_{r,s}(f)<1.
$$

Put $r'=r/2$ and $s'=s(1-1/K)$. There is a real-analytic symplectic change $\Psi:D_{r'}\times\mathbb T_{s'}^n\to D_r\times\mathbb T_s^n$, obtained by finitely many canonical transformations, for which

$$
H\circ\Psi=h+g+R,\qquad P_\Lambda g=g,\qquad P_\Lambda R=0.
$$

The estimates are

$$
N_{r',s'}(g-P_\Lambda f)\le\frac{\vartheta}{K}N_{r,s}(f),\qquad
N_{r',s/2}(R)\le2e^{-(K-2)\bar s}N_{r,s}(f),
$$

where $\bar s=\min\{s/2,\log(8/\vartheta)\}$ for $\vartheta>0$. For $f=0$ use the identity change and $g=R=0$.

## Depends on

- [Symplectic form and symplectomorphism](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/symplectic-and-contact-topology/linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md), with form $\sum_i dI_i\wedge d\varphi_i$.
- [Fourier coefficient on a circle](../../../Analysis/harmonic-analysis/fourier-series/fourier-basis-of-the-circle/coefficient.md), applied in each angle.
- [Fréchet derivative](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [A single averaging step off the resonance lattice](single-averaging-step.md), iterated on shrinking domains.

## Sources

- L. Biasco and L. Chierchia, [*On the topology of nearly-integrable Hamiltonians at simple resonances*](https://arxiv.org/pdf/1907.09434v1#page=21), [Nonlinearity 33 (2020)](https://doi.org/10.1088/1361-6544/ab7a01). In the linked manuscript see p. 8, (16), §3.1, (54), (57), and §4, Proposition 4.1, pp. 21–22, (71)–(74), (78)–(80); Lemma 4.4 and the composition preceding (126), pp. 27–32.
