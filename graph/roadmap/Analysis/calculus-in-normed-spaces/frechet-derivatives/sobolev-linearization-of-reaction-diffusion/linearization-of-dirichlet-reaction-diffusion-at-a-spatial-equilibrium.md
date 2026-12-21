# Linearization of Dirichlet reaction–diffusion at a spatial equilibrium

Let $\Omega\subset\mathbb R^n$ be a bounded domain with smooth boundary (a bounded open interval in dimension one), $m\ge1$, and let $f:\mathbb R^m\to\mathbb R^m$ be twice continuously differentiable. Write $H^k(\Omega;\mathbb R^m)$ for fields whose components and weak derivatives through order $k$ are square integrable. Take an integer $k\ge2$ with $k>n/2$ and a constant real symmetric positive-definite $m\times m$ matrix $D$. On the subspace of $H^k$ with zero boundary trace, with its inherited norm, define $F(u)=D\Delta u+f(u)$ taking values in $L^2$. Here $\Delta$ is the componentwise sum of second weak derivatives in the space variables. If $\bar u$ lies in this domain and $D\Delta\bar u+f(\bar u)=0$, the derivative on zero-trace perturbations is

$$
DF(\bar u)v=D\Delta v+Df(\bar u(\cdot))v.
$$

Consequently the linearization of $u_t=F(u)$ at $\bar u$ is $v_t=D\Delta v+Df(\bar u(\cdot))v$ with homogeneous Dirichlet boundary conditions. The matrix multiplying $v(x)$ is evaluated at the equilibrium value $\bar u(x)$, not necessarily at a constant state.

## Depends on

- [Continuous differentiability on a set](../../smooth-maps/continuous-differentiability-on-a-set.md)
- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [C^k and C^{k,α} boundary regularity of open sets in ℝⁿ](../../../function-spaces/sobolev-spaces-and-variational-foundations/ck-and-holder-boundary-regularity-on-rn.md)
- [Weak Laplacian on a set](../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-laplacian-on.md)
- [Fréchet derivative at a point](../derivative-at-a-point.md)
- [Jacobian matrix](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Sobolev trace theorem on bounded C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): the domain consists of fields whose componentwise trace vanishes, with the norm inherited from $H^k$.

## Proof depends on

- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md): since $k\ge2$, every term of the componentwise Laplacian is controlled in $L^2$ by the $H^k$ norm. The constant matrix times the Laplacian is bounded linear on this domain and equals its own derivative.
- [Pointwise reaction derivative from Sobolev space to L²](pointwise-reaction-derivative-from-sobolev-space-to-l2.md): the nonlinear remainder after subtracting the proposed derivative is exactly the remainder of the pointwise reaction. Restrict its derivative to the zero-trace subspace.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=30), §13.6, Dirichlet problem (13.56), equilibrium equation and definition (13.57), printed p. 406; derivative after Lemma 13.33 and linearized equation (13.58), p. 407; the opening paragraph of p. 408 explicitly notes that the equilibrium, hence the coefficient matrix, may depend on position.
