# Isaacson theorem: the reaction-diffusion master equation fails to converge for bimolecular reactions in three dimensions as the mesh is refined

The reaction-diffusion master equation is not a convergent discretization for bimolecular reactions in two or three dimensions: as the lattice spacing shrinks, a diffusing molecule's binding to a point target is lost.

Let a molecule hop on a cubic lattice of spacing $h$ in a periodic box in $\mathbb R^d$, $d\in\{2,3\}$, with hopping rates giving diffusion coefficient $D>0$, and let it bind at rate $\kappa/h^d$ when it occupies the lattice site of a fixed target, as in the reaction-diffusion master equation (RDME) with bimolecular rate constant $\kappa>0$. Let $T_h$ be the binding time.

**Theorem (Isaacson, 2009).** Under the hypotheses above, as $h\to0$, $\mathbb E[T_h]\to\infty$, at rate $h^{-1}$ in three dimensions and $\log(1/h)$ in two dimensions, so the probability of binding by any fixed time tends to zero; the RDME converges to a model in which the molecule never reacts:

$$
d=3:\ \mathbb E[T_h]\asymp h^{-1},\qquad d=2:\ \mathbb E[T_h]\asymp\log(1/h),\qquad \Pr[T_h\le t]\to0 .
$$

Thus the RDME approximates continuum models such as the Smoluchowski model only asymptotically, for lattice spacings large compared with the reaction radius; the source quantifies this regime and the resulting error.

## Depends on

None.

## Proof depends on

- [Smoluchowski's steady radial current](../../../../Biology/biophysics/diffusion-limited-rate/current-eq-smoluchowski.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. RDME formulation for one diffusing molecule and a fixed target.
2. Mean binding time via lattice Green's functions of the discrete Laplacian.
3. Asymptotics as $h\to0$ in two and three dimensions.
4. Interpretation as an asymptotic approximation to continuum (Smoluchowski-type) reaction models.

## Sources

- [S. A. Isaacson, *The reaction-diffusion master equation as an asymptotic approximation of diffusion to a small target*, SIAM Journal on Applied Mathematics 70(1) (2009), 77-111.](https://doi.org/10.1137/070705039)
