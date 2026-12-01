# Pressure-projection stabilized equal-order elements for nearly incompressible elasticity

**Continuous problem.** Let $\Omega_0 \subset \mathbb{R}^3$ be the reference domain of a nearly incompressible
[hyperelastic](../fibre-reinforced-hyperelasticity/hyperelastic-material.md) body. This page restricts $\Omega_0$ to a bounded Lipschitz domain. Its boundary splits as
$\partial \Omega_0 = \Gamma_{D,0} \cup \Gamma_{N,0}$ with $|\Gamma_{D,0}| > 0$, and $\mathbf{N}$ is the outward unit normal.
For a displacement $\mathbf{u}$, $\mathbf{F} = \mathbf{I} + \operatorname{Grad} \mathbf{u}$, $J = \det \mathbf{F}$ and
$\mathbf{C} = \mathbf{F}^{\mathrm{T}} \mathbf{F}$. The strain energy splits as

$$\Psi(\mathbf{C}) = U(J) + \overline\Psi(\overline{\mathbf{C}}), \qquad \overline{\mathbf{C}} = J^{-2/3} \mathbf{C}, \qquad U(J) = \frac{\kappa}{2} \Theta(J)^2,$$

with bulk modulus $\kappa > 0$ and a volumetric function $\Theta$ satisfying $\Theta(1) = 0$ and $\Theta'(1) = 1$. On this page
$\overline\Psi$ and $\Theta$ are continuously differentiable. Only displacements with $J > 0$ are admitted, and only
those for which every tensor, boundary trace and form below is defined and every integral is finite for the test fields considered.

The displacements lie in $V_{\mathbf{g}_D} = \{ \mathbf{v} \in [H^1(\Omega_0)]^3 : \mathbf{v}|_{\Gamma_{D,0}} = \mathbf{g}_D \}$, and the
test displacements lie in the corresponding space $V_0$ with zero boundary values. An additional variable is
$p \in Q = L^2(\Omega_0)$. It is not the physical hydrostatic pressure, which is $P_{\mathrm{hydro}} = -p \, \Theta'(J)$. The
**internal perturbed Lagrangian** functional is

$$\Pi^{\mathrm{PL}}(\mathbf{u}, p) = \int_{\Omega_0} \Bigl[ \overline\Psi(\overline{\mathbf{C}}) + p \, \Theta(J(\mathbf{u})) - \frac{1}{2 \kappa} p^2 \Bigr] d\mathbf{X}.$$

The load on $\Gamma_{N,0}$ is the follower pressure
$\mathbf{h}(p_{\mathrm{ext}}, \mathbf{u}) = -p_{\mathrm{ext}} J(\mathbf{u}) \mathbf{F}^{-\mathrm{T}}(\mathbf{u}) \mathbf{N}$, with a given external
pressure $p_{\mathrm{ext}} \ge 0$. The source's variational problem is posed directly, without assuming a potential for the follower load: find $(\mathbf{u}, p) \in V_{\mathbf{g}_D} \times Q$ such that,
for all $(\mathbf{v}, q) \in V_0 \times Q$,

$$a_{\mathrm{isc}}(\mathbf{u}; \mathbf{v}) + a_{\mathrm{vol}}(\mathbf{u}, p; \mathbf{v}) - l_{\mathrm{fol}}(p_{\mathrm{ext}}, \mathbf{u}; \mathbf{v}) = 0, \qquad b_{\mathrm{vol}}(\mathbf{u}; q) - c(p, q) = 0 .$$

The forms, with $\boldsymbol\Sigma(\mathbf{u}, \mathbf{v}) = \operatorname{sym}(\mathbf{F}^{\mathrm{T}} \operatorname{Grad} \mathbf{v})$, are:

- $a_{\mathrm{isc}}(\mathbf{u}; \mathbf{v}) = \int_{\Omega_0} \mathbf{S}_{\mathrm{isc}} : \boldsymbol\Sigma(\mathbf{u}, \mathbf{v}) \, d\mathbf{X}$;
- $a_{\mathrm{vol}}(\mathbf{u}, p; \mathbf{v}) = \int_{\Omega_0} p \, \mathbf{S}_{\mathrm{vol}} : \boldsymbol\Sigma(\mathbf{u}, \mathbf{v}) \, d\mathbf{X}$;
- $b_{\mathrm{vol}}(\mathbf{u}; q) = \int_{\Omega_0} \Theta(J(\mathbf{u})) \, q \, d\mathbf{X}$;
- $c(p, q) = \kappa^{-1} \int_{\Omega_0} p q \, d\mathbf{X}$;
- $l_{\mathrm{fol}}(p_{\mathrm{ext}}, \mathbf{u}; \mathbf{v}) = \int_{\Gamma_{N,0}} \mathbf{h}(p_{\mathrm{ext}}, \mathbf{u}) \cdot \mathbf{v} \, ds_X$.

The volumetric stress is $\mathbf{S}_{\mathrm{vol}} = J \Theta'(J) \mathbf{C}^{-1}$. The isochoric stress is the derivative of the
isochoric energy with respect to $\mathbf{C}$,

$$\mathbf{S}_{\mathrm{isc}} = 2 \, \frac{\partial}{\partial \mathbf{C}} \Bigl[ \overline\Psi\bigl( J^{-2/3} \mathbf{C} \bigr) \Bigr] = J^{-2/3} \Bigl[ \overline{\mathbf{S}} - \tfrac{1}{3} \bigl( \overline{\mathbf{S}} : \mathbf{C} \bigr) \mathbf{C}^{-1} \Bigr], \qquad \overline{\mathbf{S}} = 2 \, \frac{\partial \overline\Psi}{\partial \overline{\mathbf{C}}} .$$

The expanded form follows by the chain rule on symmetric positive definite $\mathbf{C}$, from
$\partial J / \partial \mathbf{C} = \tfrac{1}{2} J \mathbf{C}^{-1}$.

**Discrete method.** The **pressure-projection stabilized equal-order pair** discretizes the displacement and the pressure
by the same continuous piecewise linear (tetrahedra) or trilinear (hexahedra) elements on a mesh of cells with
$|K| > 0$. It replaces the second condition by

$$b_{\mathrm{vol}}(\mathbf{u}_h; q_h) - c(p_h, q_h) - s_h(p_h, q_h) = 0, \qquad s_h(p, q) = \sum_{K} \int_K \frac{1}{\mu_*} \bigl( p - \Pi_h p \bigr) \bigl( q - \Pi_h q \bigr) \, d\mathbf{x}, \qquad \mu_* = |K|^{1/3},$$

where $\Pi_h q|_K = |K|^{-1} \int_K q$ is the elementwise mean. The stabilization penalizes only the deviation of the
pressure from its element means. It has no free parameter, and the method remains defined in the incompressible limit
$\kappa \to \infty$, where $c$ vanishes.

## Depends on

- [Hyperelastic material](../fibre-reinforced-hyperelasticity/hyperelastic-material.md), for the strain energy and its stresses
- [Strain invariants of a fibre-reinforced solid](../fibre-reinforced-hyperelasticity/strain-invariants-of-a-fibre-reinforced-solid.md), for $J$ and the isochoric tensor $\overline{\mathbf{C}}$

## Proof depends on

## Sources

- E. Karabelas, M. A. F. Gsell, G. Haase, G. Plank and C. M. Augustin, "An accurate, robust, and efficient finite element framework with applications to anisotropic, nearly and fully incompressible elasticity", *Computer Methods in Applied Mechanics and Engineering* 394 (2022), 114887, <https://doi.org/10.1016/j.cma.2022.114887>. Read in the accepted author manuscript of that article, in its JATS with MathML (Europe PMC):
    - Section 2.1:
        - the boundary split with $|\Gamma_{D,0}| > 0$ and the follower load $\mathbf{h}$;
        - the split (2)–(3), and $U$ in (4) with $\Theta(1) = 0$ and $\Theta'(1) = 1$;
        - the perturbed Lagrangian functional (5), and the statement that $p$ is not the physical hydrostatic pressure, with $P_{\mathrm{hydro}} = -p \Theta'(J)$;
        - the spaces $V_{\mathbf{g}_D}$ and $Q$, the residuals (6)–(7) with the forms that follow them, and $\mathbf{S}_{\mathrm{vol}}$ and $\overline{\mathbf{S}}$ after (8);
    - Section 2.3.1: the equal-order pair, the stabilization (24) and $\mu_* = |K|^{1/3}$.

    The source writes $\mathbf{S}_{\mathrm{isc}}$ through a deviatoric operator that it defines in an appendix; the retained copy does not contain that appendix. This page does not use that operator. It derives $\mathbf{S}_{\mathrm{isc}}$ directly from the isochoric term of the functional (5), and the expanded formula is derived on this page.

    The regularity, positivity and finiteness conditions are restrictions of this page. Also not stated:
    - the MINI-element variant, the follower-load condensation and the numerical comparisons;
    - the stability of the stabilized pair, since the source cites it from other work.
