# Dispersed-fibre invariant under uniaxial extension

Consider an incompressible material with one family of fibres with mean direction $\mathbf{M}$ and dispersion parameter
$\kappa \in [0, \tfrac{1}{3}]$. Its generalized fibre invariant is

$$I_4^\star = \kappa I_1 + (1 - 3\kappa) I_4, \qquad I_1 = \operatorname{tr} \mathbf{C}, \quad I_4 = \mathbf{M} \cdot \mathbf{C} \mathbf{M},$$

as in the [Gasser–Ogden–Holzapfel strain energy](gasser-ogden-holzapfel-dispersed-fibre-strain-energy.md). A common
tension–compression switch lets the fibres contribute to the energy only when $I_4^\star > 1$.

Take the isochoric uniaxial deformation $\mathbf{F} = \operatorname{diag}(\lambda, \lambda^{-1/2}, \lambda^{-1/2})$ with
$\lambda > 0$, stretching along $\mathbf{M} = \mathbf{e}_1$. Then $I_1 = \lambda^2 + 2 \lambda^{-1}$, $I_4 = \lambda^2$, and

$$I_4^\star(\lambda) = \lambda^2 (1 - 2\kappa) + 2\kappa \lambda^{-1} .$$

For $0 < \kappa \le \tfrac{1}{3}$ its minimum over $\lambda > 0$ is

$$\min_{\lambda > 0} I_4^\star = 3 \kappa^{2/3} (1 - 2\kappa)^{1/3}, \qquad \text{attained at } \lambda^3 = \frac{\kappa}{1 - 2\kappa} \le 1,$$

with $\lambda = 1$ only when $\kappa = \tfrac{1}{3}$. In particular $I_4^\star > 1$ does not imply that the mean fibre
direction is extended: the switch $I_4^\star > 1$ can admit compressed mean fibres.

Fibres in other directions behave differently. A direction $\mathbf{N}$ at angle $\Theta$ to $\mathbf{M}$ has squared stretch

$$\mathbf{N} \cdot \mathbf{C} \mathbf{N} = \lambda^2 \cos^2 \Theta + \lambda^{-1} \sin^2 \Theta = 1 + \lambda^{-1} (\lambda - 1) \bigl[ (\lambda^2 + \lambda + 1) \cos^2 \Theta - 1 \bigr].$$

So for $\lambda > 1$ such a fibre is extended exactly when $\cos^2 \Theta > 1 / (\lambda^2 + \lambda + 1)$. Even when the mean
direction is extended, the fibres at large angles to it are shortened.

## Depends on

- [Gasser–Ogden–Holzapfel dispersed-fibre strain energy](gasser-ogden-holzapfel-dispersed-fibre-strain-energy.md), for the generalized invariant
- [Strain invariants of a fibre-reinforced solid](strain-invariants-of-a-fibre-reinforced-solid.md), for $I_1$ and $I_4$

## Proof depends on

## Sources

- G. A. Holzapfel and R. W. Ogden, "On the tension–compression switch in soft fibrous solids", *European Journal of Mechanics A/Solids* 49 (2015), 561–569, <https://doi.org/10.1016/j.euromechsol.2014.09.005>, pp. 562–563:
    - Section 1, equations (8)–(9) and the discussion of the switch;
    - Section 2.1: the deformation (13), the invariants (14)–(16), the minimum (17) with its location, stated for $\kappa \in [0, 1/3]$, the remark that $I_4^\star > 1$ does not require $\lambda > 1$, the angle condition (18)–(20), and the remark that fibres at large angles to an extended mean direction are shortened.

    The minimum is stated here for $0 < \kappa \le 1/3$. The source's modelling recommendation for the switch is not part of the statement.
