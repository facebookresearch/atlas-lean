# The SMC++ curvature-penalized spline objective

**Definition (Terhorst, Kamm and Song, Online Methods, “Regularization”).** Let $R=[a,b]\subset\mathbb{R}$ with $a<b$. For this definition, let $\mathcal{S}(R)$ consist of functions $f:R\to\mathbb{R}$ that are twice continuously differentiable on $R$ (with one-sided derivatives at the endpoints) and that restrict to a polynomial of degree at most three on each interval $[x_{i-1},x_i]$, $i=1,\ldots,m$, of some finite partition $a=x_0<x_1<\cdots<x_m=b$. The partition may depend on $f$; this definition does not prescribe how SMC++ chooses its knots.

Given a real-valued objective functional $\mathcal{Q}:\mathcal{S}(R)\to\mathbb{R}$ and a real penalty weight $\lambda>0$, define the curvature-penalized objective at $f\in\mathcal{S}(R)$ by

$$
\mathcal{Q}(f)-\lambda\int_R \bigl(f''(t)\bigr)^2\,dt,
$$

where $f''(t)$ is the second derivative at the spline argument $t$. The integral measures roughness separately from the smoothness restriction imposed by the spline class.

In SMC++, the integral is taken over the compact support of the fitted spline, and $\mathcal{Q}(f)$ is the expected complete-data log-likelihood used in the EM fitting step.

## Sources

- J. Terhorst, J. A. Kamm and Y. S. Song, *Robust and scalable inference of population history from hundreds of unphased whole genomes*, Nat. Genet. 49 (2017), 303–309, Online Methods, “Regularization,” first paragraph, displayed roughness formula, and the penalized criterion immediately following it. <https://doi.org/10.1038/ng.3748>
