# Blue Moon Ensemble Correction for Constrained Free-Energy Gradients

For a scalar reaction coordinate, the free-energy derivative is a ratio of constrained-ensemble averages of the constraint multiplier plus a curvature term, weighted by the inverse square root of the Fixman factor; without this weight, constrained sampling gives a biased marginal.

Let $D$ be $\mathbb{R}^n$ or a flat torus $\mathbb{R}^n/(L\mathbb{Z})^n$, $M$ a constant symmetric positive-definite mass matrix, $\beta>0$, $V\in C^1(D)$ and $\xi\in C^2(D;\mathbb{R})$. Let $I\subset\mathbb{R}$ be an open interval such that $\nabla\xi\neq0$ on $\xi^{-1}(I)$ and $\xi^{-1}(J)$ is compact for every compact $J\subset I$ (automatic on the torus). For $z\in I$ let $\Sigma_z=\xi^{-1}(z)$ with Euclidean surface measure $\sigma_z$, let $Z=\nabla\xi^{\top}M^{-1}\nabla\xi$ be the Fixman factor, and define

$$
A(z)=-\beta^{-1}\log\int_D\delta(\xi(q)-z)\,e^{-\beta V(q)}\,dq=-\beta^{-1}\log\int_{\Sigma_z}\frac{e^{-\beta V}}{|\nabla\xi|}\,d\sigma_z .
$$

The constrained ensemble at level $z$ is the probability measure $\langle\cdot\rangle_c$ on pairs $(q,p)$ under which $q\in\Sigma_z$ has density proportional to $e^{-\beta V}$ with respect to the surface measure $\sigma^M_z$ induced on $\Sigma_z$ by the metric $M$, and, given $q$, $p$ is a centered Gaussian vector supported on $\{p:\nabla\xi(q)^{\top}M^{-1}p=0\}$ with covariance $\beta^{-1}(M-\nabla\xi\nabla\xi^{\top}/Z)$; it is the invariant measure of the constrained Hamiltonian (SHAKE or RATTLE) dynamics. Define

$$
\lambda(q,p)=\frac{\nabla\xi^{\top}M^{-1}\nabla V-p^{\top}M^{-1}\nabla^2\xi\,M^{-1}p}{Z},\qquad G(q)=\frac{\nabla\xi^{\top}M^{-1}\nabla^2\xi\,M^{-1}\nabla\xi}{Z^2},
$$

so that the force $-\nabla V+\lambda\nabla\xi$ in $M\ddot q=-\nabla V+\lambda\nabla\xi$ preserves both $\xi(q)=z$ and $\nabla\xi^{\top}M^{-1}p=0$. Then $A\in C^1(I)$ and for every $z\in I$

$$
A'(z)=\frac{\left\langle Z^{-1/2}\left(\lambda+\beta^{-1}G\right)\right\rangle_c}{\left\langle Z^{-1/2}\right\rangle_c}.
$$

Moreover, for every bounded measurable $\varphi$ on $\Sigma_z$, the average of $\varphi$ under the conditional measure proportional to $e^{-\beta V}|\nabla\xi|^{-1}\sigma_z$ equals $\langle Z^{-1/2}\varphi\rangle_c/\langle Z^{-1/2}\rangle_c$; the unweighted constrained average agrees with it for all $\varphi$ only when $Z$ is constant $\sigma_z$-almost everywhere on $\Sigma_z$.

## Context

The blue moon ensemble lets free-energy profiles along a reaction coordinate be computed from constrained molecular dynamics, the standard method for barriers of chemical reactions and conformational changes; the Fixman reweighting and curvature correction are what make the constrained averages unbiased.

## Depends on

None.

## Proof depends on

None.

## Expansion

In mass-weighted coordinates $y=M^{1/2}q$ one has $|\nabla_y\xi|^2=Z$, and the coarea formula gives $\delta(\xi-z)\,dq=(\det M)^{-1/2}Z^{-1/2}\,d\sigma^M_z$, which yields the reweighting statement. Averaging the quadratic form in $\lambda$ over the tangent Gaussian gives $\beta^{-1}\big(\operatorname{tr}(M^{-1}\nabla^2\xi)-ZG\big)$, so the momentum average of $\lambda+\beta^{-1}G$ equals the local mean force $Z^{-1}\nabla\xi^{\top}M^{-1}\nabla V-\beta^{-1}\operatorname{div}(M^{-1}\nabla\xi/Z)$. Finally, the derivative of $A$ equals the conditional average of this local mean force, proved by integrating $\varphi'(\xi)e^{-\beta V}$ by parts against compactly supported test functions $\varphi\in C^\infty_c(I)$. The prerequisites are the coarea formula on $C^2$ hypersurfaces, surface measures induced by a constant metric, second moments of Gaussian measures on subspaces, and integration by parts on $D$.

## Sources

- E. A. Carter, G. Ciccotti, J. T. Hynes, R. Kapral, Constrained reaction coordinate dynamics for the simulation of rare events, Chem. Phys. Lett. 156 (1989) 472-477. [doi:10.1016/S0009-2614(89)87314-2](https://doi.org/10.1016/S0009-2614%2889%2987314-2)
- M. Sprik, G. Ciccotti, Free energy from constrained molecular dynamics, J. Chem. Phys. 109 (1998) 7737-7744. [doi:10.1063/1.477419](https://doi.org/10.1063/1.477419)
