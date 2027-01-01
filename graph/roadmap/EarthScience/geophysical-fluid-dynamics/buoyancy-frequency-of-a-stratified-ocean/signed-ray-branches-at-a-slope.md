# Signed ray branches for internal waves at a slope

Let $N>0$ and $0<\omega<N$. In the $(x,z)$ plane use the dispersion relation $\omega=N|k_x|/K$ with $K=|\mathbf k|>0$. Write $\theta=\arcsin(\omega/N)$, $\tau=(\cos\alpha,\sin\alpha)$, $\mathbf n=(-\sin\alpha,\cos\alpha)$ and $0\le\alpha\le\pi/2$. Put $q=\mathbf k\cdot\tau$ and take the group velocity to be $\mathbf v=\nabla_{\mathbf k}(N|k_x|/K)$.

There are unique signs $\varepsilon,\sigma\in\{-1,1\}$ such that

$$
\mathbf k=\varepsilon K(\sin\theta,-\sigma\cos\theta),\qquad
\mathbf v=\frac{\varepsilon N\cos\theta}{K}(\cos\theta,\sigma\sin\theta).
$$

In particular $\sigma$ is the sign of the ray slope, and

$$
q=\varepsilon K\sin(\theta-\sigma\alpha),\qquad
\mathbf v\cdot\mathbf n=\frac{N\cos\theta}{K^2}\sigma q.
$$

For a prescribed nonzero $q$ and prescribed $\sigma$, exactly one wavevector exists if $\sin(\theta-\sigma\alpha)\ne0$, with $K=|q|/|\sin(\theta-\sigma\alpha)|$. Otherwise no wavevector on that branch realizes $q$. At $\alpha=\theta$ the positive-slope branch therefore has only tangential rays.

## Depends on

- [Buoyancy frequency for linear stratification](brunt-vaisala-from-gradient.md)
- [Group velocity from dispersion](../../../Physics/waves-and-acoustics/superposition-beats-and-group-velocity/group-velocity-of-a-wave-packet.md): use the wavevector gradient in the two-dimensional model.
- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- The chain rule away from $k_x=0$, the derivative of the absolute value there, and the sine subtraction formula.

## Expansion

Check the source for the angle convention. Retain the sign of the horizontal wavevector component when differentiating the positive frequency branch. Treat a vanishing sine factor before dividing.

## Sources

- D. Varma, M. Mathur and T. Dauxois, *Instabilities in internal gravity waves*, Mathematics in Engineering 5(1) (2023), for the plane-wave model.
