# Lovett-Mou-Buff-Wertheim Equation

The equilibrium density of a classical fluid in an external potential obeys an exact gradient identity, $\nabla\ln\rho+\beta\nabla V=\int c\,\nabla\rho$, linking the density profile to the inhomogeneous direct correlation function.

Let $\beta>0$ and consider a grand canonical classical fluid in $\mathbb{R}^3$ with a stable, even, finite-range pair potential and an external potential $V\in C^1(\mathbb{R}^3)$ with $\int e^{-\beta V}<\infty$. Let $\rho(\mathbf r)$ and $\rho^{(2)}(\mathbf r_1,\mathbf r_2)=\rho(\mathbf r_1)\rho(\mathbf r_2)\bigl(1+h(\mathbf r_1,\mathbf r_2)\bigr)$ be the one- and two-body densities, and let

$$
H(\mathbf r_1,\mathbf r_2)=\rho(\mathbf r_1)\delta(\mathbf r_1-\mathbf r_2)+\rho(\mathbf r_1)\rho(\mathbf r_2)h(\mathbf r_1,\mathbf r_2).
$$

Assume the grand canonical averages $\langle\sum_i|\nabla V(\mathbf x_i)|\rangle$ and $\langle N\sum_i|\nabla V(\mathbf x_i)|\rangle$ are finite.

**Theorem.** (i) The density is differentiable and, for every $\mathbf r_1$,

$$
\nabla\rho(\mathbf r_1)=-\beta\int_{\mathbb{R}^3}H(\mathbf r_1,\mathbf r_2)\,\nabla V(\mathbf r_2)\,d\mathbf r_2 .
$$

(ii) If moreover $\rho>0$ and there is a kernel $c(\mathbf r_1,\mathbf r_2)$ satisfying the inhomogeneous Ornstein-Zernike equation $h(\mathbf r_1,\mathbf r_2)=c(\mathbf r_1,\mathbf r_2)+\int c(\mathbf r_1,\mathbf r_3)\rho(\mathbf r_3)h(\mathbf r_3,\mathbf r_2)\,d\mathbf r_3$, with all integrals below absolutely convergent, then

$$
\nabla\ln\rho(\mathbf r_1)+\beta\nabla V(\mathbf r_1)=\int_{\mathbb{R}^3}c(\mathbf r_1,\mathbf r_2)\,\nabla\rho(\mathbf r_2)\,d\mathbf r_2 .
$$

## Context

The equation is the exact starting point for the statistical mechanics of liquid-vapor interfaces, capillary-wave theory and wall sum rules, and it is satisfied by every consistent density functional. It expresses that a rigid translation of the external field translates the density profile.

## Depends on

None.

## Proof depends on

None.

## Expansion

For $\mathbf a\in\mathbb{R}^3$ the potential $V(\cdot+\mathbf a)$ produces the density $\rho(\cdot+\mathbf a)$ because the pair interaction is translation invariant. Differentiating the grand canonical expression for $\rho$ with respect to $\mathbf a$ at $\mathbf a=0$, which the moment hypotheses justify by dominated convergence, gives the density-response kernel $H$ and part (i). Since the Ornstein-Zernike relation says that $\delta(\mathbf r_1-\mathbf r_2)/\rho(\mathbf r_1)-c(\mathbf r_1,\mathbf r_2)$ is the inverse kernel of $H$, applying it to (i) yields (ii). Prerequisites include differentiation under grand canonical sums and integrals, the translation-covariance lemma, and the operator form of the inhomogeneous Ornstein-Zernike relation.

## Sources

- [R. A. Lovett, C. Y. Mou and F. P. Buff, The structure of the liquid-vapor interface, J. Chem. Phys. 65 (1976) 570-572](https://doi.org/10.1063/1.433110)
- [M. S. Wertheim, Correlations in the liquid-vapor interface, J. Chem. Phys. 65 (1976) 2377-2381](https://doi.org/10.1063/1.433352)
