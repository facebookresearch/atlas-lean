# Sandstede-Scheel-Wulff centre-manifold reduction for spiral-wave meandering

Near a Hopf instability of a rotating spiral, solutions on the center manifold obey a skew product on the Euclidean group; along a Hopf cycle the tip stays bounded unless the frequency ratio is an integer, and drifts linearly exactly when the resonant Fourier coefficient is nonzero.

Let $\partial_tu=D\Delta u+f(u)$ on $\mathbb{R}^2$ have a rigidly rotating spiral whose linearization has, besides the neutral Euclidean modes, a simple pair of eigenvalues crossing the imaginary axis transversally, the rest of the spectrum being stable, as in the source.

**Theorem (Sandstede, Scheel and Wulff, 1997; Barkley, 1994).** Under the hypotheses above solutions on a locally invariant center manifold satisfy

$$
\dot p=e^{i\theta}V(q),\qquad \dot\theta=\Omega(q),\qquad \dot q=\Phi(q).
$$

Let $q(t)$ be a $T$-periodic cycle of $\dot q=\Phi(q)$, $\omega_2=2\pi/T$, $\omega_1$ the mean of $\Omega(q(t))$, and $h(t)=e^{i(\theta(t)-\omega_1t)}V(q(t))$, with Fourier coefficients $h_k$, $\sum_k|h_k|<\infty$. If $\omega_1/\omega_2\notin\mathbb{Z}$, then $p$ is bounded: $p(t)=p_*+e^{i\omega_1t}g(t)$ with $g$ $T$-periodic, a closed epicycle if $\omega_1/\omega_2\in\mathbb{Q}$ and quasi-periodic otherwise. If $\omega_1=m\omega_2$ with $m\in\mathbb{Z}$, then $p(t)=h_{-m}t+O(1)$, so the tip drifts linearly iff $h_{-m}\ne0$.

## Depends on

None.

## Proof depends on

- [Statement of the local Hopf bifurcation theorem on ℝᴺ](../../../systems-biology/regulatory-and-signalling-circuits/three-variable-repressilator/hopf-bifurcation-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Center-manifold reduction near a Hopf instability of a rotating spiral to a skew product over the Euclidean group, for solutions on the center manifold
2. Reconstruction of the tip motion along a periodic Hopf cycle as the integral of a rotated periodic velocity
3. Fourier analysis of the reconstructed velocity: bounded epicycles unless the frequency ratio is an integer, and linear drift exactly when the resonant coefficient is nonzero

## Sources

- [B. Sandstede, A. Scheel and C. Wulff, *Dynamics of spiral waves on unbounded domains using center-manifold reductions*, J. Differential Equations 141 (1997), 122-149](https://doi.org/10.1006/jdeq.1997.3326)
- [D. Barkley, *Euclidean symmetry and the dynamics of rotating spiral waves*, Phys. Rev. Lett. 72 (1994), 164-167](https://doi.org/10.1103/PhysRevLett.72.164)
