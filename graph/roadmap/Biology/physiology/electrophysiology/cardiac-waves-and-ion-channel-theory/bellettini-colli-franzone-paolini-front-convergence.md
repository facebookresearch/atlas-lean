# Bellettini-Colli Franzone-Paolini convergence of cardiac fronts to anisotropic curvature flow

For an anisotropic bistable reaction-diffusion equation on the whole space with weak forcing, a model of cardiac excitation fronts, well-prepared half-level sets converge as the layer width tends to zero to a surface moving by anisotropic mean curvature plus a constant driving term.

Let $A$ be smooth, symmetric, bounded with bounded derivatives and uniformly positive definite on $\mathbb{R}^d$, $\varphi(x,\xi)=\sqrt{A(x)\xi\cdot\xi}$, $W$ a smooth double well with nondegenerate minima $W(0)=W(1)=0$ and $W>0$ on $(0,1)$, $\sigma_W=\int_0^1\sqrt{2W}$, and $k\in\mathbb{R}$. Let $\Theta$ be the increasing heteroclinic, $\Theta'=\sqrt{2W(\Theta)}>0$, $\Theta(-\infty)=0$, $\Theta(+\infty)=1$, $\Theta(0)=\tfrac12$. Let $\Gamma_0$ be a compact smooth hypersurface with tubular neighbourhood $N$ of width $r_0>0$, and let $d_0$ be smooth, equal on $N$ to the signed distance to $\Gamma_0$ in the metric dual to $\varphi$, with constant sign and $|d_0|\ge\delta>0$ on each component of $\mathbb{R}^d\setminus N$. For $\varepsilon>0$ let $u_\varepsilon$ solve $\partial_tu=\operatorname{div}(A\nabla u)-\varepsilon^{-2}W'(u)+\varepsilon^{-1}k$ on $\mathbb{R}^d$ with $u_\varepsilon(\cdot,0)=\Theta(-d_0/\varepsilon)$, and let $\Gamma(t)$, $t\in[0,T]$, be a smooth solution of the flow below, with normal $\nu$ pointing into $\{u<\tfrac12\}$.

**Theorem (Bellettini, Colli Franzone and Paolini, 1997).** Under the hypotheses above $\{u_\varepsilon(\cdot,0)=\tfrac12\}=\Gamma_0$, and the Hausdorff distance between $\{u_\varepsilon(\cdot,t)=\tfrac12\}$ and $\Gamma(t)$ tends to $0$ uniformly on $[0,T]$, where

$$
V=\varphi(x,\nu)\Bigl(\frac{k}{\sigma_W}-\kappa_\varphi\Bigr),\qquad \kappa_\varphi=\operatorname{div}\bigl(\nabla_\xi\varphi(x,\nu)\bigr).
$$

## Depends on

- [Cardiac eikonal-curvature wavefront relation](../monodomain-and-reentrant-conduction/cardiac-eikonal-curvature-relation.md)

## Proof depends on

- [Modica–Mortola sharp-interface Gamma-convergence](../../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/diffusive-energy/phase-field-gradient-flows/modica-mortola-sharp-interface-gamma-convergence.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Anisotropic Allen-Cahn equation on the whole space with balanced double well and weak forcing
2. Well-prepared data from the increasing heteroclinic standing wave and a sign-preserving truncation of the anisotropic signed distance
3. Convergence of the half-level sets to the anisotropic forced curvature flow up to any time before singularities

## Sources

- [G. Bellettini, P. Colli Franzone and M. Paolini, *Convergence of front propagation for anisotropic bistable reaction-diffusion equations*, Asymptot. Anal. 15 (1997), 325-358](https://doi.org/10.3233/asy-1997-153-406)
