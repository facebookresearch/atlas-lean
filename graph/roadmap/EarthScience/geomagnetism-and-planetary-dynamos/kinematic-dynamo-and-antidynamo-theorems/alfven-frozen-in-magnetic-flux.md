# Alfvén's frozen-in magnetic flux theorem

In a perfectly conducting fluid the magnetic flux through every material surface is constant in time, so magnetic field lines move with the fluid.

## Statement

Let $\Omega\subset\mathbb{R}^3$ be open, let $T>0$, and let $\mathbf{u}:\Omega\times[0,T]\to\mathbb{R}^3$ be a velocity field of class $C^1$. Write $\mathbf{X}(\mathbf{a},t)$ for its flow map, defined by $\partial_t\mathbf{X}=\mathbf{u}(\mathbf{X},t)$ and $\mathbf{X}(\mathbf{a},0)=\mathbf{a}$, and let $K\subset\Omega$ be a compact set with $\mathbf{X}(K,t)\subset\Omega$ for $0\le{t}\le{T}$. Let $\mathbf{B}:\Omega\times[0,T]\to\mathbb{R}^3$ be of class $C^1$ and satisfy the ideal induction equation and the solenoidal condition:

$$
\partial_t\mathbf{B}=\nabla\times(\mathbf{u}\times\mathbf{B}),\qquad\nabla\cdot\mathbf{B}=0.
$$

Then the following hold.

1. Flux conservation. Let $S_0\subset{K}$ be any compact, oriented, piecewise $C^1$ surface, and let $S(t)=\mathbf{X}(S_0,t)$ be the material surface it becomes. Then:

$$
\frac{d}{dt}\int_{S(t)}\mathbf{B}\cdot{d}\mathbf{S}=0,\qquad0\le{t}\le{T}.
$$

2. Cauchy solution. Suppose also that $\rho>0$ is a $C^1$ density satisfying $\partial_t\rho+\nabla\cdot(\rho\mathbf{u})=0$. Let $F_{ij}=\partial{X_i}/\partial{a_j}$ be the deformation gradient, with summation over $j$. Then the following holds for every $\mathbf{a}\in{K}$:

$$
\frac{B_i(\mathbf{X}(\mathbf{a},t),t)}{\rho(\mathbf{X}(\mathbf{a},t),t)}=F_{ij}(\mathbf{a},t)\,\frac{B_j(\mathbf{a},0)}{\rho(\mathbf{a},0)}.
$$

In particular, the flow carries every field line of $\mathbf{B}(\cdot,0)$ onto a field line of $\mathbf{B}(\cdot,t)$.

## Remarks

For a material surface, the flux rule gives the rate of change of flux as the integral of $\partial_t\mathbf{B}+\mathbf{u}(\nabla\cdot\mathbf{B})-\nabla\times(\mathbf{u}\times\mathbf{B})$ over $S(t)$. Under the hypotheses this integrand vanishes identically. With a finite magnetic diffusivity $\eta>0$, the induction equation gains the term $\eta\nabla^2\mathbf{B}$ and flux is no longer conserved exactly.

## Depends on

- [Faraday's flux rule](../../../Physics/fields-electromagnetism/magnetostatics-and-induction/faraday-flux-rule.md)

## Proof depends on

- [Faraday's flux rule](../../../Physics/fields-electromagnetism/magnetostatics-and-induction/faraday-flux-rule.md)

## Sources

- Alfvén, H. (1942). Existence of electromagnetic-hydrodynamic waves. *Nature* 150.
- Moffatt, H. K. (1978). *Magnetic Field Generation in Electrically Conducting Fluids*. Cambridge University Press.
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*. Cambridge University Press.
