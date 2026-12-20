# Saddle-node bifurcation criterion for smooth 0D energy-balance models

In a smooth zero-dimensional Budyko–Sellers energy-balance model, a critical point where ice-albedo amplification exactly balances longwave damping with nonzero albedo curvature is a nondegenerate saddle-node (fold) bifurcation separating two local equilibria from none.

Let $C > 0$, $A, B > 0$, and let $\alpha \in C^2(\mathbb{R}, [0, 1))$ be a twice continuously differentiable albedo profile. Consider the parameter-dependent [zero-dimensional Budyko–Sellers model](zero-dimensional-budyko-sellers-model.md) $C\,\dot{T} = F(T, Q) := Q(1 - \alpha(T)) - (A + B\,T)$ for $Q > 0$. Suppose $(T_c, Q_c) \in \mathbb{R} \times (0, \infty)$ satisfies the equilibrium and marginal-stability conditions

$$
F(T_c, Q_c) = 0, \qquad \frac{\partial F}{\partial T}(T_c, Q_c) = -Q_c \alpha'(T_c) - B = 0,
$$

together with the nondegeneracy condition $\alpha''(T_c) \neq 0$. Since $\alpha(T_c) < 1$, the transversality condition $\partial_Q F(T_c, Q_c) = 1 - \alpha(T_c) > 0$ holds automatically.

Then there is a neighborhood $U \times V$ of $(T_c, Q_c)$ in $\mathbb{R} \times (0, \infty)$ on which the equilibrium set $\{(T, Q) \in U \times V : F(T, Q) = 0\}$ is the graph of a unique $C^2$ function $Q = \phi(T)$ satisfying $\phi(T_c) = Q_c$, $\phi'(T_c) = 0$, and

$$
\phi''(T_c) = \frac{Q_c \alpha''(T_c)}{1 - \alpha(T_c)} \neq 0.
$$

Consequently, for $Q$ on the side of $Q_c$ matching the sign of $\alpha''(T_c)$ there are exactly two equilibria in $U$, one asymptotically stable ($\partial_T F < 0$) and one unstable ($\partial_T F > 0$), while on the opposite side of $Q_c$ there are no equilibria in $U$.

## Depends on

- [Zero-dimensional Budyko–Sellers energy-balance model](zero-dimensional-budyko-sellers-model.md)
- [Local attraction in a scalar energy-balance model](../stability-of-nonlinear-climate-feedback/local-attraction-in-a-scalar-energy-balance-model.md)

## Proof depends on

- [Zero-dimensional Budyko–Sellers energy-balance model](zero-dimensional-budyko-sellers-model.md)
- [Local attraction in a scalar energy-balance model](../stability-of-nonlinear-climate-feedback/local-attraction-in-a-scalar-energy-balance-model.md)
- [Lyapunov's indirect method, instability](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-unstable-of-has-fderiv-at.md)

## Sources

- M. Ghil, *Climate stability for a Sellers-type model*, J. Atmos. Sci. 33(1) (1976), 3–20, [DOI:10.1175/1520-0469(1976)033<0003:CSFAST>2.0.CO;2](https://doi.org/10.1175/1520-0469(1976)033<0003:CSFAST>2.0.CO;2).
- H. Kaper and H. Engler, *Mathematics and Climate*, SIAM (2013), Chapters 3–4, [DOI:10.1137/1.9781611972610](https://doi.org/10.1137/1.9781611972610).
- Y. A. Kuznetsov, *Elements of Applied Bifurcation Theory*, 3rd ed., Springer (2004), Section 3.2, [DOI:10.1007/978-1-4757-3978-7](https://doi.org/10.1007/978-1-4757-3978-7).
