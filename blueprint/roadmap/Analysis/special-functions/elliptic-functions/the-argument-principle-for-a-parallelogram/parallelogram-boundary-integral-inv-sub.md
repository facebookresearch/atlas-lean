# The boundary integral of $1/(z - w)$ over a parallelogram

Let
$z_0, \omega_1, \omega_2 \in \mathbb{C}$ with $\operatorname{Im}(\omega_2/\omega_1) \ne 0$ (that is,
$\omega_1, \omega_2$ linearly independent over $\mathbb{R}$), and let
$w = z_0 + t_1\omega_1 + t_2\omega_2$ with $0 < t_1, t_2 < 1$. Then

$$\oint_{\partial D} \frac{dz}{z - w} = 2\pi i\,\sigma,$$

where the left side is `parallelogramBoundaryIntegral (fun z ↦ (z - w)⁻¹) z₀ ω₁ ω₂`, and
$\sigma = 1$ if $\operatorname{Im}(\omega_2/\omega_1) > 0$ (the boundary
$z_0 \to z_0 + \omega_1 \to z_0 + \omega_1 + \omega_2 \to z_0 + \omega_2 \to z_0$ runs
counterclockwise) and $\sigma = -1$ otherwise.
