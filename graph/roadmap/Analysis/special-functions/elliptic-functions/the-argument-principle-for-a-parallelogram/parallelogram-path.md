# The boundary of a parallelogram as a closed path

For
$z_0, \omega_1, \omega_2 \in \mathbb{C}$, the closed path
$z_0 \to z_0 + \omega_1 \to z_0 + \omega_1 + \omega_2 \to z_0 + \omega_2 \to z_0$ made of four
segments, each traversed in a quarter of the parameter interval. It is
piecewise $C^1$ (`isPiecewiseC1_parallelogramPath`) and its range is the boundary of the
parallelogram (`mem_range_parallelogramPath_iff`). When the four side integrands
$t \mapsto g(z_0 + t\omega_1)\,\omega_1$, $t \mapsto g(z_0 + \omega_1 + t\omega_2)\,\omega_2$,
$t \mapsto g(z_0 + \omega_2 + t\omega_1)\,\omega_1$ and $t \mapsto g(z_0 + t\omega_2)\,\omega_2$ are
interval-integrable on $[0, 1]$, the curve integral of $g(z)\,dz$ along it is
`parallelogramBoundaryIntegral g z₀ ω₁ ω₂` (`curveIntegral_parallelogramPath`); this holds in
particular when $g$ is continuous on the boundary
(`curveIntegral_parallelogramPath_of_continuousOn`). Without integrability the two can differ:
the curve integral is one Bochner integral over $[0, 1]$, which is $0$ as soon as one side's
integrand is not integrable, while `parallelogramBoundaryIntegral` sets only that side's integral
to $0$.
