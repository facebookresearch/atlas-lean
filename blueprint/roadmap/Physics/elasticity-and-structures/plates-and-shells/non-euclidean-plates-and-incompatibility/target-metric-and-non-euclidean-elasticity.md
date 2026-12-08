# Target metric and non-Euclidean elastic energy

A non-Euclidean elastic body is a three-dimensional manifold equipped with a smooth reference Riemannian target metric $\bar g$ that need not embed isometrically into Euclidean space, with elastic energy penalizing the mismatch between the induced metric and $\bar g$.

**Definition.** Let $\Omega \subset \mathbb{R}^3$ be a bounded connected open domain with Lipschitz boundary, and let $\bar g \colon \overline{\Omega} \to \operatorname{Sym}^+_3(\mathbb{R})$ be a $C^2$ symmetric positive-definite tensor field (the **target metric**), with unique symmetric positive-definite square root $A(x) = \bar g(x)^{1/2}$. For an orientation-preserving deformation $y \in W^{1,2}(\Omega; \mathbb{R}^3)$ with $\det \nabla y > 0$ almost everywhere, the **induced metric** (right Cauchy–Green tensor) is $g(x) = \nabla y(x)^{\mathsf{T}} \nabla y(x)$ and the **effective elastic distortion** is $F_{\mathrm{el}}(x) = \nabla y(x)\, A(x)^{-1}$.

Given a frame-indifferent, nonnegative stored-energy density $W \colon \mathbb{R}^{3\times 3} \to [0, \infty]$ satisfying $W(RF) = W(F)$ for all $R \in \mathrm{SO}(3)$, $W(F) = 0$ precisely when $F \in \mathrm{SO}(3)$, and $W(F) \ge c_0 \operatorname{dist}^2(F, \mathrm{SO}(3))$ ($c_0 > 0$), the **non-Euclidean three-dimensional elastic energy** of $y$ is

$$
\mathcal{E}_{\bar g}[y] = \int_\Omega W\bigl(\nabla y(x)\, \bar g(x)^{-1/2}\bigr)\, \sqrt{\det \bar g(x)}\, dx.
$$

Because $A(x) = \bar g(x)^{1/2}$ is positive definite everywhere on $\overline{\Omega}$, both $\bar g(x)^{-1/2}$ and $\sqrt{\det \bar g(x)} > 0$ are well-defined and bounded. A configuration $y$ is called **stress-free** when $\nabla y(x)^{\mathsf{T}} \nabla y(x) = \bar g(x)$ almost everywhere on $\Omega$, so that $\mathcal{E}_{\bar g}[y] = 0$.

## Depends on

- [The isotropic elastic energy is nonnegative](../../isotropic-elastic-energy/elastic-energy-nonneg.md)

## Proof depends on

None.

## Sources

- E. Efrati, E. Sharon, and R. Kupferman, "Elastic theory of unconstrained non-Euclidean plates", *Journal of the Mechanics and Physics of Solids* 57 (2009), 762–775, Section 2, [doi:10.1016/j.jmps.2008.12.004](https://doi.org/10.1016/j.jmps.2008.12.004).
- M. Lewicka and M. R. Pakzad, "Scaling laws for non-Euclidean plates and the $W^{2,2}$ isometric immersions of Riemannian metrics", *ESAIM: Control, Optimisation and Calculus of Variations* 17 (2011), 1158–1173, Section 1, [doi:10.1051/cocv/2010039](https://doi.org/10.1051/cocv/2010039).
