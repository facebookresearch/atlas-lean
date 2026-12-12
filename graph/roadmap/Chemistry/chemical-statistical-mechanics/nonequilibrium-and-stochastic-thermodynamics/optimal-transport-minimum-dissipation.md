# Optimal-Transport Bound on Minimum Dissipation

For overdamped Langevin dynamics steered in finite time from one density to another, the total entropy production is at least the squared Wasserstein-2 distance between the endpoint densities divided by mobility, temperature and duration, and this bound is sharp.

Let $d\ge1$, mobility $\mu>0$, temperature $T>0$, duration $\tau>0$, and let $U:\mathbb{R}^{d}\times[0,\tau]\to\mathbb{R}$ be a smooth control potential. Consider $dX_{t}=-\mu\nabla U(X_{t},t)\,dt+\sqrt{2\mu k_{B}T}\,dW_{t}$ and assume its density $\rho_{t}$ is smooth and positive, has finite second moment for each $t$, and that the local mean velocity $v_{t}=-\mu\nabla U(\cdot,t)-\mu k_{B}T\nabla\ln\rho_{t}$ satisfies $\int_{0}^{\tau}\int|v_{t}|^{2}\rho_{t}\,dx\,dt<\infty$. The mean total entropy production (system entropy change plus heat released divided by $T$) is

$$
\Delta S_{\mathrm{tot}}=\frac{1}{\mu T}\int_{0}^{\tau}\int_{\mathbb{R}^{d}}|v_{t}(x)|^{2}\rho_{t}(x)\,dx\,dt .
$$

Then

$$
\Delta S_{\mathrm{tot}}\ge\frac{W_{2}(\rho_{0},\rho_{\tau})^{2}}{\mu T\tau},
$$

where $W_{2}$ is the quadratic Wasserstein distance. The bound is sharp: the infimum of $\Delta S_{\mathrm{tot}}$ over admissible potentials with the prescribed endpoints equals the right side, and it is attained whenever the displacement interpolation between $\rho_{0}$ and $\rho_{\tau}$ is smooth and positive, by the potential that makes $v_{t}$ the constant-speed geodesic velocity field.

## Context

This bound gives the minimal thermodynamic cost of finite-time transformations of a Brownian system, such as fast compression of optically trapped colloids or controlled molecular state preparation, and connects stochastic thermodynamics with optimal transport.

## Depends on

None.

## Proof depends on

None.

## Expansion

The Fokker-Planck equation is the continuity equation $\partial_{t}\rho_{t}+\nabla\cdot(\rho_{t}v_{t})=0$, so the Benamou-Brenier formula $W_{2}(\rho_{0},\rho_{\tau})^{2}=\tau\inf\int_{0}^{\tau}\int|v|^{2}\rho\,dx\,dt$ over solutions of the continuity equation gives the inequality. The identification of $\Delta S_{\mathrm{tot}}$ with the kinetic action uses the first law and integration by parts with decay at infinity. For sharpness, the optimal velocity field is a gradient by Brenier's theorem, so $v=-\mu\nabla U-\mu k_{B}T\nabla\ln\rho$ can be solved for $U$ along the geodesic. Key sub-lemmas: the Benamou-Brenier dynamic formulation, Brenier's theorem with regularity of displacement interpolation, the entropy-production identity for diffusions, and an approximation argument for the infimum when the geodesic is not smooth.

## Sources

- [E. Aurell, C. Mejia-Monasterio and P. Muratore-Ginanneschi, Optimal protocols and optimal transport in stochastic thermodynamics, Phys. Rev. Lett. 106 (2011) 250601](https://doi.org/10.1103/PhysRevLett.106.250601)
- [J.-D. Benamou and Y. Brenier, A computational fluid mechanics solution to the Monge-Kantorovich mass transfer problem, Numer. Math. 84 (2000) 375-393](https://doi.org/10.1007/s002110050002)
