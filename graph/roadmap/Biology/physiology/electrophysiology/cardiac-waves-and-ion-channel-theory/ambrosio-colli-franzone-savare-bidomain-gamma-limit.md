# Ambrosio-Colli Franzone-Savare Gamma-limit of bidomain energies

The phase-field energies of the cardiac bidomain model Gamma-converge to an anisotropic perimeter whose surface tension is, in general, not given by any single quadratic form when the intracellular and extracellular conductivities are not proportional.

Let $\Omega\subset\mathbb{R}^d$ be bounded Lipschitz, $M_i,M_e$ constant symmetric positive definite matrices, and $W$ a smooth double-well potential with wells $0,1$. For $\varepsilon>0$ let $F_\varepsilon(u)=\varepsilon\,\mathcal B(u)+\varepsilon^{-1}\int_\Omega W(u)\,dx$, where $\mathcal B(u)$ is the bidomain quadratic form, the minimum over $u_i-u_e=u$ of $\frac12\int(M_i\nabla u_i\cdot\nabla u_i+M_e\nabla u_e\cdot\nabla u_e)$ under the bidomain current balance.

**Theorem (Ambrosio, Colli Franzone and Savare, 2000).** Under the hypotheses above $F_\varepsilon$ Gamma-converges in $L^1(\Omega)$ to

$$
F(u)=\int_{J_u}\varphi(\nu_u)\,d\mathcal H^{d-1}\quad\text{for }u\in BV(\Omega;\{0,1\}),
$$

and $+\infty$ otherwise, where $\varphi$ is convex and positively one-homogeneous. If $M_e=\lambda M_i$ for some $\lambda>0$, $\varphi(\nu)$ is a multiple of $\sqrt{M\nu\cdot\nu}$ for a matrix $M$; for generic non-proportional pairs $\varphi$ is not of this form.

## Depends on

- [Bidomain model of cardiac tissue](../tissue-models/bidomain-model.md)

## Proof depends on

- [Modica–Mortola sharp-interface Gamma-convergence](../../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/diffusive-energy/phase-field-gradient-flows/modica-mortola-sharp-interface-gamma-convergence.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Bidomain energy as a nonlocal quadratic form obtained by minimizing over intra- and extracellular potentials, scaled with a double-well potential
2. Gamma-convergence via blow-up, slicing and the optimal-profile problem in each normal direction
3. Characterization of the limiting surface tension and proof that it is not Riemannian when the tensors are not proportional

## Sources

- [L. Ambrosio, P. Colli Franzone and G. Savare, *On the asymptotic behaviour of anisotropic energies arising in the cardiac bidomain model*, Interfaces Free Bound. 2 (2000), 213-266](https://doi.org/10.4171/IFB/19)
