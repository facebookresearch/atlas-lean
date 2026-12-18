# Cristini-Lowengrub-Nie theorem on linear shape instability and self-similar evolution of growing tumours

Linear analysis of the nutrient-diffusion, Darcy-flow tumour model shows that for low vascularization the tumour shape becomes unstable, with a critical apoptosis parameter at which perturbations evolve self-similarly.

Consider the nondimensional free-boundary model in two or three dimensions: nutrient $\Delta\sigma = \sigma$ in the tumour with $\sigma = 1$ on the boundary, pressure with $\Delta p = -(\sigma - A)$ (proliferation minus apoptosis parameter $A$), Laplace condition $p = G^{-1}\kappa$ with adhesion parameter $G$, and normal velocity $V = -\partial p/\partial n$; perturb a radial tumour of radius $R$ by $\delta(t)Y_l$ in a spherical harmonic of degree $l \ge 2$.

**Theorem (Cristini–Lowengrub–Nie 2003).** Under the hypotheses above the shape factor $\delta/R$ obeys a linear ODE with explicit coefficients in $R$, $A$, $G$ and $l$; it is unstable, $\frac{d}{dt}(\delta/R) > 0$, exactly when

$$
G > G_l(R, A) ,
$$

for an explicit critical value $G_l(R, A)$, and along the critical curve $G = G_l(R, A)$ perturbations evolve self-similarly with constant shape factor. Weak adhesion (large $G$) and low vascularization therefore produce invasive fingering.

## Depends on

None.

## Proof depends on

- [Fredholm alternative for second-order linear elliptic boundary-value problems](../../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/fredholm-alternative-for-elliptic-bvp.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Nondimensional free-boundary tumour model with apoptosis and adhesion parameters
2. Linear perturbation of the radial solution in spherical harmonics and the shape-factor ODE
3. Critical curves for shape instability and self-similar evolution

## Sources

- [V. Cristini, J. Lowengrub and Q. Nie, *Nonlinear simulation of tumor growth*, J. Math. Biol. 46 (2003), 191-224](https://doi.org/10.1007/s00285-002-0174-6)
