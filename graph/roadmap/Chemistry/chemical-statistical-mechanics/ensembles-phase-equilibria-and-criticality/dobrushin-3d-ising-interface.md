# Dobrushin Rigid Interface in the Three-Dimensional Ising Model

At sufficiently low temperature, the three-dimensional Ising model with plus boundary values above a horizontal plane and minus values below has a Gibbs state with a localised, rigid interface. This state is not invariant under vertical translations, so phases can coexist stably in three dimensions.

Consider the Ising model on $\mathbb{Z}^3$ with energy $-\sum_{\langle x y \rangle} \sigma_x \sigma_y$ over nearest-neighbour pairs, zero field and inverse temperature $\beta > 0$. Let $\Lambda_L = \{-L, \dots, L\}^3$ and define the Dobrushin boundary condition $\omega^{\pm}$ by $\omega^{\pm}_x = +1$ if $x_3 \ge 1$ and $\omega^{\pm}_x = -1$ if $x_3 \le 0$. Let $\mu_{L, \beta}^{\pm}$ be the Gibbs measure on $\{-1, +1\}^{\Lambda_L}$ with boundary condition $\omega^{\pm}$, extended by $\omega^{\pm}$ outside $\Lambda_L$. Then there exist $\beta_0 < \infty$ and a function $\varepsilon : (\beta_0, \infty) \to (0, 1)$ with $\varepsilon(\beta) \to 0$ as $\beta \to \infty$ such that, for every $\beta > \beta_0$, every weak subsequential limit $\mu$ of $(\mu_{L, \beta}^{\pm})_{L \ge 1}$ is a Gibbs measure satisfying

$$
\mu(\sigma_x) \ge 1 - \varepsilon(\beta) \quad (x_3 \ge 1), \qquad \mu(\sigma_x) \le -\big(1 - \varepsilon(\beta)\big) \quad (x_3 \le 0) .
$$

In particular $\mu \circ \theta_{e_3}^{-1} \neq \mu$ for the vertical shift $(\theta_{e_3} \sigma)_x = \sigma_{x + e_3}$, so $\mu$ is a Gibbs measure that is not translation invariant.

## Context

Dobrushin's theorem was the first rigorous proof that a stable planar interface between two coexisting phases exists in a lattice model of a fluid or alloy, giving a microscopic basis for surface tension and wetting phenomena. It contrasts with the two-dimensional situation, where all Gibbs states are translation invariant.

## Depends on

None.

## Proof depends on

None.

## Expansion

Configurations with Dobrushin boundary conditions are described by a unique infinite interface (a surface of dual plaquettes) separating the plus and minus regions, together with finite closed contours on either side. The interface is decomposed into its horizontal plateau at height $\tfrac12$ and finite excitations called walls, and a cluster-expansion argument shows that each wall of area $k$ costs at least $c \beta k$ in energy relative to the flat interface even after summing out the contours, so the probability that the interface deviates from the plane above a given column decays exponentially in the size of the deviation, uniformly in $L$. Peierls estimates for the finite contours control thermal flips away from the interface, and together these give the magnetization bounds uniformly in $L$, which pass to every weak limit; non-invariance follows since $1 - \varepsilon(\beta) > 0$. Prerequisites are the dual-plaquette contour representation, Peierls bounds, cluster expansions for polymer systems with exponentially small activities, and closedness of the set of Gibbs measures under weak limits.

## Sources

- [R. L. Dobrushin, Gibbs State Describing Coexistence of Phases for a Three-Dimensional Ising Model, Theory Probab. Appl. 17 (1973), 582-600](https://doi.org/10.1137/1117073)
