# Uniform Robin strength uniquely maximizes the first eigenvalue of a ball at fixed boundary mean

Let $B=B(0,R)\subset\mathbb R^3$, $R>0$, and $S=\partial B$ with surface area measure $dS$. For a real continuous boundary coefficient $\beta$ write $b=|S|^{-1}\int_S\beta\,dS$. With outward normal convention $\partial_n u+\beta u=0$, define the lowest Robin level by

$$
 \lambda(\beta)=\inf_{0\ne u\in H^1(B;\mathbb R)}\frac{\int_B|\nabla u|^2\,dx+\int_S\beta|u|^2\,dS}{\int_B|u|^2\,dx}.
$$

Then $\lambda(\beta)\le\lambda(b)$, where $\lambda(b)$ is the level for the constant function $b$. Equality holds **only** if $\beta\equiv b$. No sign restriction on the boundary strength or its mean is required. The optimal level is

$$
 \lambda(b)=\begin{cases}
 z^2/R^2,&b>0,\quad 0<z<\pi,\quad z\cot z=1-bR,\\
 0,&b=0,\\
 -z^2/R^2,&b<0,\quad z>0,\quad z\coth z=1-bR.
 \end{cases}
$$

At the optimum every minimizing function is a scalar multiple of one strictly positive radial profile. The comparison concerns a fixed **mean**, not pointwise ordering of the two coefficients.

## Depends on

- [Rayleigh quotient](../../p-lya-s-conjecture-on-laplacian-eigenvalues/rayleigh-quotient.md): here the numerator also has a boundary term and all nonzero $H^1$ tests are allowed; their boundary values are not required to vanish.
- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): use real square-integrable functions on the ball with square-integrable weak first derivatives.
- [Sobolev trace theorem on bounded C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): in the boundary integral $\int_S\beta|u|^2\,dS$, $u$ stands for the trace of $u$ on $S$.
- [Surface measure on the boundary](../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md): $dS$ is surface measure on $S$ and $|S|$ is the total surface area.

## Proof depends on

- [Green's first identity](../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md)
- [Continuous derivatives up to the boundary](../../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Expansion

A good expansion links:

- Existence and uniqueness of the root $z\in(0,\pi)$ of $z\cot z=1-bR$ for $b>0$, and of the root $z>0$ of $z\coth z=1-bR$ for $b<0$.
- Laplacian of a radial function on $\mathbb R^3$: for $w(x)=h(|x|)$, $\Delta w=\frac1r(rh)''$ away from the origin.
- The strictly positive radial profile of the ball (a multiple of $\sin(\kappa r)/r$, the constant, or $\sinh(\kappa r)/r$) solving $-\Delta w=\lambda(b)w$ with the Robin condition of constant strength $b$.
- Ground-state identity for the constant coefficient $b$: for $v\in H^1(B)$, the Robin energy of $v$ minus $\lambda(b)\int_Bv^2\,dx$ equals $\int_Bw^2|\nabla(v/w)|^2\,dx$.
- Density in $H^1(B)$ of the restrictions to $B$ of smooth functions on $\mathbb R^3$.
- Product rule in $H^1(B)$ for a multiplier smooth on a neighbourhood of $\overline B$.
- A function of $H^1$ on a connected open set with zero weak gradient is almost everywhere constant.
- Rotation invariance of surface measure on the sphere $S$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=369), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §§13.1.1–13.1.3, (13.1.1)–(13.1.6), printed pp. 359–361, for the Robin boundary form; Ivrii writes the boundary condition with an inward normal.

- F. Della Pietra, N. Gavitone and H. Kovařík, *Optimizing the first eigenvalue of some quasilinear operators with respect to boundary conditions*, ESAIM Control Optim. Calc. Var. 23 (2017), 1381–1395, Theorem 3.1 and Remark 3.1, pp. 6–7 of arXiv:1511.03596v1. Among nonnegative Robin coefficients of fixed positive integral, the maximizer is unique; on a ball it is constant. The extension to sign-changing coefficients or nonpositive mean and the explicit level and root equations are derived here.
