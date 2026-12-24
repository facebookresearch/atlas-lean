# Global weak solutions with quasi-static nutrient

Use the domain, notation and hypotheses of the [Cahn–Hilliard–nutrient model with chemotaxis and active transport](../global-weak-solutions-of-the-cahn-hilliard-nutrient-model-with-robin-supply.md), with the changes below.

**Theorem (quasi-static nutrient).** Let $\eta > 0$ be a constant (it controls active transport) and $D \in C^0(\mathbb{R})$ a mobility with $D_0 \le D \le D_1$ for positive constants $D_0, D_1$. The quasi-static system keeps the equations for $\varphi$ and $\mu$ and the conditions $\nabla\varphi \cdot \nu = \nabla \mu \cdot \nu = 0$, and replaces the nutrient equation and its boundary condition by

$$
0 = \operatorname{div}\big(D(\varphi) \nabla \sigma\big) - \eta \operatorname{div}\big(D(\varphi) \nabla \varphi\big) - \lambda_c\, \sigma\, h(\varphi) \ \text{ in } \Omega \times (0,T), \qquad D(\varphi) \nabla \sigma \cdot \nu = K(\sigma_\infty - \sigma) \ \text{ on } \Gamma \times (0,T),
$$

with no initial datum for $\sigma$. Assume the hypotheses above, except that $A > 0$ is arbitrary (the condition $A > 2\chi_\varphi^2/(\chi_\sigma R_1)$ is not needed).

**Theorem 2.3.** For every $T > 0$ there exists a weak solution with $\sigma, \mu \in L^2(0,T; H^1)$ and $\varphi \in L^\infty(0,T; H^1) \cap H^1(0,T; (H^1)^*)$; if moreover $\sigma_\infty \in L^\infty(0,T; L^2(\Gamma))$, then $\sigma \in L^\infty(0,T; H^1)$.

Here the [weak formulation](weak-formulation-with-robin-nutrient-supply.md) retains the first two identities and $\varphi(0)=\varphi_0$, drops the time derivative and initial condition for $\sigma$, and uses the following third identity for almost every time and all $z\in H^1$, with boundary values understood as traces:

$$
\int_\Gamma K(\sigma_\infty-\sigma)z\,d\mathcal H^{d-1}
=\int_\Omega \big[D(\varphi)(\nabla\sigma-\eta\nabla\varphi)\cdot\nabla z+\lambda_c\sigma h(\varphi)z\big]\,dx.
$$

## Depends on

- [Model and hypotheses](../global-weak-solutions-of-the-cahn-hilliard-nutrient-model-with-robin-supply.md)
- [Weak formulation with Robin nutrient supply](weak-formulation-with-robin-nutrient-supply.md)

## Proof depends on

- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Aubin–Lions–Simon compactness theorem](../../../../Analysis/partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/aubin-lions-simon-compactness.md)

## Sources

- Harald Garcke and Kei Fong Lam, *Well-posedness of a Cahn–Hilliard system modelling tumour growth with chemotaxis and active transport*, [arXiv:1511.06143v2](https://arxiv.org/abs/1511.06143v2) (2016), system (1.11), Assumption 2.1, Definition 2.2, (2.7a)–(2.7c) and Theorem 2.3 (pp. 7–8), (6.11)–(6.13) (pp. 23–24). The arXiv listing for v2, dated 25 May 2016, reports acceptance for publication (listing read 19 December 2026).
