# Ball existence theorem for minimizers in polyconvex nonlinear elasticity

In three-dimensional nonlinear elasticity, a polyconvex and $(p, q, r)$-coercive stored-energy functional with $p \ge 2, q \ge p/(p-1), r > 1$ is sequentially weakly lower semicontinuous and attains its global minimum on the admissible space of orientation-preserving Sobolev deformations.

**Theorem (Ball).** Let $\Omega \subset \mathbb{R}^3$ be a bounded connected open domain with Lipschitz boundary $\partial\Omega = \overline{\Gamma_0} \cup \overline{\Gamma_1}$ where $\Gamma_0$ has positive surface measure. Let $W \colon \mathbb{M}^3_+ \to \mathbb{R}$ be a polyconvex stored-energy function with continuous convex representative $\Phi(\mathbf{F}, \mathbf{H}, \delta)$ satisfying Ball $(p, q, r)$-coercivity with $p \ge 2$, $q \ge \frac{p}{p-1}$, $r > 1$, and $W(\mathbf{F}) \to +\infty$ as $\det\mathbf{F} \downarrow 0$. Define the admissible space

$$
\mathcal{A} = \bigl\{\varphi \in W^{1,p}(\Omega; \mathbb{R}^3) : \operatorname{cof}\nabla\varphi \in L^q(\Omega),\, \det\nabla\varphi \in L^r(\Omega),\, \det\nabla\varphi > 0 \text{ a.e.},\, \varphi = \varphi_0 \text{ on } \Gamma_0\bigr\},
$$

assumed nonempty, and let the dead-load potential $L(\varphi)$ be weakly continuous on $\mathcal{A}$ and dominated by the coercivity growth. If $\inf_{\varphi \in \mathcal{A}} I[\varphi] < \infty$ where

$$
I[\varphi] = \int_\Omega W(\nabla\varphi(x))\, dx - L(\varphi),
$$

then there exists at least one global minimizer $\varphi_* \in \mathcal{A}$ attaining $I[\varphi_*] = \inf_{\varphi \in \mathcal{A}} I[\varphi]$. An analogous existence theorem holds on the incompressible manifold $\det\nabla\varphi = 1$ almost everywhere for $p \ge 2, q \ge p/(p-1)$.

## Depends on

- [Ball polyconvexity and coercivity of three-dimensional stored-energy functions](ball-polyconvexity-and-coercivity-of-hyperelastic-energies.md)

## Proof depends on

- [Ball polyconvexity and coercivity of three-dimensional stored-energy functions](ball-polyconvexity-and-coercivity-of-hyperelastic-energies.md)

## Expansion

Decompose Ball's direct-method existence theorem into modular analytic components:

1. **Weak continuity of null Lagrangians ($\operatorname{cof}\nabla\varphi$ and $\det\nabla\varphi$):** Prove that if $\varphi_k \rightharpoonup \varphi$ in $W^{1,p}(\Omega; \mathbb{R}^3)$ ($p \ge 2$) and $\operatorname{cof}\nabla\varphi_k \rightharpoonup \mathbf{H}$ in $L^q$ ($q \ge p/(p-1)$), then $\mathbf{H} = \operatorname{cof}\nabla\varphi$, and similarly $\det\nabla\varphi_k \rightharpoonup \det\nabla\varphi$ in $L^r$ ($r > 1$).
2. **Sequential weak lower semicontinuity:** Apply Tonelli's convexity lower-semicontinuity theorem to $\Phi(\nabla\varphi_k, \operatorname{cof}\nabla\varphi_k, \det\nabla\varphi_k)$ to obtain $\liminf_{k\to\infty} I[\varphi_k] \ge I[\varphi]$.
3. **Preservation of $\det\nabla\varphi > 0$ and boundary condition:** Use $W(\mathbf{F}) \to +\infty$ as $\det\mathbf{F} \downarrow 0$ and compact Sobolev trace on $\Gamma_0$ to prove the weak limit belongs to $\mathcal{A}$.

## Sources

- J. M. Ball, "Convexity conditions and existence theorems in nonlinear elasticity", *Archive for Rational Mechanics and Analysis* 63 (1977), 337–403, Theorem 7.3 and Theorem 7.7, [doi:10.1007/BF00279992](https://doi.org/10.1007/BF00279992).
- P. G. Ciarlet, *Mathematical Elasticity, Volume I: Three-Dimensional Elasticity* (North-Holland, 1988), Chapter 7, Theorem 7.7-1, [ISBN 978-0-444-70259-3](https://www.sciencedirect.com/bookseries/studies-in-mathematics-and-its-applications/vol/20/suppl/C).
