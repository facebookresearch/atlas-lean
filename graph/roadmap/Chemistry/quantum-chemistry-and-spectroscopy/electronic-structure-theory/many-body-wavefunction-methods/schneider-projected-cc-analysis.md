# Schneider Local Well-Posedness of Projected Coupled Cluster

If the coupled-cluster function is locally strongly monotone around the exact amplitudes, every sufficiently accurate projected coupled-cluster method has a locally unique, quasi-optimal solution with a quadratic energy error.

Let $\mathbb{V}$ be the real Hilbert space of cluster amplitudes $t = (t_\mu)$ for a fixed finite spin-orbital basis and reference $\Phi_0$, with norm $\|t\| = \|T\Phi_0\|_{H^1}$ where $T = \sum_\mu t_\mu X_\mu$, and let $\mathbb{V}'$ be its dual with pairing $\langle \cdot, \cdot \rangle$. The coupled-cluster function $f : \mathbb{V} \to \mathbb{V}'$ and energy $\mathcal{E} : \mathbb{V} \to \mathbb{R}$ are

$$
\langle f(t), s \rangle = \langle S\Phi_0 | e^{-T} H e^{T} | \Phi_0 \rangle, \qquad \mathcal{E}(t) = \langle \Phi_0 | H e^{T} | \Phi_0 \rangle,
$$

with $S = \sum_\mu s_\mu X_\mu$. Let $t^*$ satisfy $f(t^*) = 0$, and assume there are $\delta > 0$, $\gamma > 0$ and $L > 0$ such that for all $t, s$ in the closed ball $B_\delta(t^*)$:

$$
\langle f(t) - f(s), t - s \rangle \ge \gamma \|t - s\|^2, \qquad \|f(t) - f(s)\|_{\mathbb{V}'} \le L \|t - s\| .
$$

Let $\mathbb{V}_d \subset \mathbb{V}$ be the subspace of amplitudes supported on a chosen set of excitations, for example singles and doubles, and let $\varepsilon_d = \inf_{v \in \mathbb{V}_d} \|t^* - v\|$.

**Theorem.** If $(1 + L/\gamma)\, \varepsilon_d < \delta$, then the projected equations $\langle f(t_d), s_d \rangle = 0$ for all $s_d \in \mathbb{V}_d$ have exactly one solution $t_d \in \mathbb{V}_d \cap B_\delta(t^*)$, and

$$
\|t^* - t_d\| \le \frac{L}{\gamma}\, \varepsilon_d .
$$

If moreover $f$ and $\mathcal{E}$ are twice continuously differentiable with bounded second derivatives on $B_\delta(t^*)$, let $z^* \in \mathbb{V}$ be the unique solution of the dual (Lambda) equation $\mathcal{E}'(t^*) s + \langle f'(t^*) s, z^* \rangle = 0$ for all $s \in \mathbb{V}$. Then there is a constant $C$ independent of $\mathbb{V}_d$ with

$$
|\mathcal{E}(t^*) - \mathcal{E}(t_d)| \le C \, \|t^* - t_d\| \Big( \|t^* - t_d\| + \inf_{z_d \in \mathbb{V}_d} \|z^* - z_d\| \Big) .
$$

## Context

This gives the first rigorous numerical-analysis foundation for truncated coupled cluster: existence, local uniqueness and quasi-optimal convergence, with the energy converging at roughly twice the rate of the amplitudes. Schneider establishes the monotonicity hypothesis when the reference determinant is sufficiently close to the exact ground state, relative to a spectral gap, and Rohwedder and Schneider derive the dual-weighted energy estimate.

## Depends on

None.

## Proof depends on

None.

## Expansion

Existence follows from the acute-angle consequence of Brouwer's fixed-point theorem in the finite-dimensional space $\mathbb{V}_d$: with $v_d$ a best approximation, $\langle f(t), t - v_d \rangle \ge \gamma r^2 - L \varepsilon_d r > 0$ on the sphere of radius $r$ just above $L\varepsilon_d / \gamma$ around $v_d$, which lies in $B_\delta(t^*)$. Uniqueness is immediate from strong monotonicity, and the Cea-type estimate follows from $\gamma \|t_d - t^*\|^2 \le \langle f(t_d) - f(t^*), v_d - t^* \rangle \le L \|t_d - t^*\| \varepsilon_d$. For the energy, the Lagrangian $\mathcal{L}(t, z) = \mathcal{E}(t) + \langle f(t), z \rangle$ is stationary at $(t^*, z^*)$, agrees with $\mathcal{E}(t_d)$ at $(t_d, z_d)$ for every $z_d \in \mathbb{V}_d$, and is affine in $z$, so a second-order Taylor bound gives the estimate; $z^*$ exists because strong monotonicity makes $f'(t^*)$ coercive. A fully rigorous proof needs Brouwer's theorem in its acute-angle form, Lax-Milgram for the dual equation, Taylor bounds in Hilbert spaces, and, for the chemical hypothesis, Schneider's monotonicity lemma based on the spectral gap of the reference Fock operator.

## Sources

- [R. Schneider, Analysis of the projected coupled cluster method in electronic structure calculation, Numer. Math. 113 (2009) 433-471](https://doi.org/10.1007/s00211-009-0237-3)
- [T. Rohwedder and R. Schneider, Error estimates for the coupled cluster method, ESAIM: M2AN 47 (2013) 1553-1582](https://doi.org/10.1051/m2an/2013075)
