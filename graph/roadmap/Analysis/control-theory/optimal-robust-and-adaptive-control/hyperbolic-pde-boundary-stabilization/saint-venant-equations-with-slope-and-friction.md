# One-dimensional Saint-Venant shallow-water balance laws with slope and friction

The 1D Saint-Venant equations model open-channel water depth $H(x, t) > 0$ and mean velocity $V(x, t)$ on a sloped reach $[0, L]$ with bottom friction, forming a $2 \times 2$ hyperbolic balance law that is subcritical (fluvial) when $0 < V < \sqrt{gH}$.

Let $L > 0$, let $g > 0$ be gravitational acceleration, let $S_b \ge 0$ be the constant channel bottom slope, and let $C_f \ge 0$ be the quadratic friction coefficient (Chézy friction $S_f(H, V) = C_f V^2 / H$ for $H > 0$). On $(0, L) \times (0, T)$, the **1D Saint-Venant shallow-water balance laws** for water depth $H > 0$ and cross-sectional mean velocity $V$ are defined by

$$
\partial_t H + \partial_x (H V) = 0, \qquad \partial_t V + \partial_x\!\left(\frac{1}{2} V^2 + g H\right) = g\, S_b - C_f\, \frac{V^2}{H}.
$$

Its characteristic speeds are $\lambda_1(H, V) = V - \sqrt{g H}$ and $\lambda_2(H, V) = V + \sqrt{g H}$ (matching the flat-bed shallow-water characteristic speeds). A flow state $(H, V)$ with $H > 0$ and $V > 0$ is **subcritical (fluvial)** if the Froude number satisfies $F = V / \sqrt{g H} < 1$, so that $\lambda_1 < 0 < \lambda_2$ (one characteristic enters at $x = 0$ and one enters at $x = L$). When $S_b > 0$ and $C_f > 0$, a **uniform steady state** $(H^*, V^*)$ with $H^* > 0$, $V^* > 0$ satisfies the slope–friction balance $g S_b H^* = C_f (V^*)^2$.

## Depends on

- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](one-dimensional-quasilinear-hyperbolic-balance-law.md)
- [Characteristic speeds of the shallow-water equations](../../../../EarthScience/geophysical-fluid-dynamics/nonlinear-shallow-water-equations/shallow-water-characteristic-speeds.md)
- [Conservative and primitive shallow-water forms agree at positive depth](../../../../EarthScience/geophysical-fluid-dynamics/nonlinear-shallow-water-equations/shallow-water-conservative-iff-primitive.md)

## Proof depends on

- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](one-dimensional-quasilinear-hyperbolic-balance-law.md)
- [Characteristic speeds of the shallow-water equations](../../../../EarthScience/geophysical-fluid-dynamics/nonlinear-shallow-water-equations/shallow-water-characteristic-speeds.md)
- [Conservative and primitive shallow-water forms agree at positive depth](../../../../EarthScience/geophysical-fluid-dynamics/nonlinear-shallow-water-equations/shallow-water-conservative-iff-primitive.md)

## Sources

- [G. Bastin and J.-M. Coron, *Stability and Boundary Stabilization of 1-D Hyperbolic Systems*, Birkhäuser, 2016](https://doi.org/10.1007/978-3-319-32062-5), Chapter 1, Section 1.4.1 and Chapter 5, Section 5.1.
- [J.-M. Coron, B. d'Andréa-Novel, and G. Bastin, A Lyapunov approach to control irrigation canals modeled by Saint-Venant equations, *1999 European Control Conference (ECC)* (1999), 3178–3183](https://doi.org/10.23919/ECC.1999.7099816), Section II.
