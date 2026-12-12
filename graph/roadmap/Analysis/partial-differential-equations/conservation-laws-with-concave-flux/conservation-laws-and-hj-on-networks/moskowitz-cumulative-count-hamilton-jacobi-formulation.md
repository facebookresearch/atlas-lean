# Moskowitz cumulative-count Hamilton–Jacobi formulation of LWR traffic

The Moskowitz function $N(x, t)$ is a cumulative vehicle count: its space derivative is minus the traffic density, and it satisfies the Hamilton–Jacobi equation $\partial_t N - f(-\partial_x N) = 0$, whose Hamiltonian is the fundamental diagram $f$.

Let $\rho_{\max} > 0$ and let $f : [0, \rho_{\max}] \to [0, \infty)$ be a continuous concave fundamental diagram with $f(0) = f(\rho_{\max}) = 0$. Given $T > 0$ and an initial density $\rho_0 \in L^\infty(\mathbb{R}; [0, \rho_{\max}])$, a **Moskowitz function** is a Lipschitz function $N : \mathbb{R} \times [0, T] \to \mathbb{R}$ with $\partial_x N(x, t) \in [-\rho_{\max}, 0]$ for a.e. $(x, t)$, solving the **Moskowitz Hamilton–Jacobi equation**

$$
\partial_t N(x, t) - f\bigl(-\partial_x N(x, t)\bigr) = 0 \quad \text{in } \mathbb{R} \times (0, T), \qquad N(x, 0) = N_0(x) := -\int_0^x \rho_0(y)\, dy.
$$

The density is $\rho = -\partial_x N$, and $N(x, t)$ is the cumulative number of vehicles, in continuous mass units, counted relative to a reference vehicle. Equivalently, with the convex Hamiltonian $H(p) = -f(-p)$ for $p \in [-\rho_{\max}, 0]$, the equation reads $\partial_t N + H(\partial_x N) = 0$.

## Depends on

- [Lighthill–Whitham–Richards traffic conservation law with concave fundamental diagram](../macroscopic-traffic-flow-pdes/lwr-traffic-flow-conservation-law.md)

## Proof depends on

- [Lighthill–Whitham–Richards traffic conservation law with concave fundamental diagram](../macroscopic-traffic-flow-pdes/lwr-traffic-flow-conservation-law.md)

## Sources

- [C. G. Claudel and A. M. Bayen, Lax–Hopf based incorporation of internal boundary conditions into Hamilton–Jacobi equation. Part I: Theory, *IEEE Trans. Automat. Control* 55 (2010), 1142–1157](https://doi.org/10.1109/TAC.2010.2041976), Section I (Definition 1.3, eq. (4), and the interpretation of the Moskowitz function as a cumulative number of vehicles).
- [J.-P. Aubin, A. M. Bayen, and P. Saint-Pierre, Dirichlet problems for some Hamilton–Jacobi equations with inequality constraints, *SIAM J. Control Optim.* 47 (2008), 2348–2380](https://doi.org/10.1137/060659569), Section 1.1 (the cumulated number of vehicles as a primitive of the density in space, solving a Hamilton–Jacobi equation with concave flux).
- [G. F. Newell, A simplified theory of kinematic waves in highway traffic, part I: General theory, *Transp. Res. Part B* 27 (1993), 281–287](https://doi.org/10.1016/0191-2615(93)90038-C) and [C. F. Daganzo, A variational formulation of kinematic waves: basic theory and complex boundary conditions, *Transp. Res. Part B* 39 (2005), 187–196](https://doi.org/10.1016/j.trb.2004.04.003) (credited by Claudel–Bayen, Section I, for the cumulative count and its link with Hamilton–Jacobi equations).
