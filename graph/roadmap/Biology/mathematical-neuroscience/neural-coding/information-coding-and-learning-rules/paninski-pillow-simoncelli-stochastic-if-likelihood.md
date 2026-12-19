# Paninski-Pillow-Simoncelli log-concavity of the stochastic integrate-and-fire likelihood

For a leaky integrate-and-fire neuron with Gaussian noise, fixed leak and fixed noise level, the likelihood of an observed spike train is log-concave in the stimulus filter, baseline input, spike-history weights and reset, so every local maximum of the likelihood is global.

Let $dV = \big(-g V + k \cdot x(t) + b + \sum_j h(t - t_j)\big) dt + \sigma dW_t$ between spikes, with fixed leak $g > 0$ and fixed noise level $\sigma > 0$, stimulus filter $k$ acting on a stimulus $x$ that is continuous on $[0, T]$, constant input $b$, spike-history current $h = \sum_l \beta_l h_l$ in a finite basis of functions $h_l$ continuously differentiable on $[0, \infty)$, threshold $V_{\mathrm{th}}$ and reset $V_r < V_{\mathrm{th}}$; the likelihood of each interspike interval is the first-passage density of $V$ through $V_{\mathrm{th}}$ starting at $V_r$. On each interspike interval the drift is then continuous in time, extended to the closed interval by its one-sided limits at the endpoints.

**Theorem (Paninski, Pillow and Simoncelli, 2004).** Under the hypotheses above, with $g$ and $\sigma$ fixed, the log-likelihood $\ell(k, b, h, V_r)$ of an observed spike train is concave. The parameters enter the drift and the initial value affinely, so for an interspike interval starting at $t_0$ with the next spike at $t_0 + t$ the event

$$
E_\epsilon = \big\{ V_s < V_{\mathrm{th}} \text{ for } t_0 \le s < t_0 + t,\ V_{t_0 + t} \ge V_{\mathrm{th}} - \epsilon \big\}
$$

is, after subtracting the parameter-dependent mean path, a convex set of Gaussian noise paths shifted affinely by the parameters, so by the Prekopa-Leindler inequality $P(E_\epsilon)$ is log-concave in the parameters. The killed transition density vanishes linearly at the threshold, so $P(E_\epsilon)$ is of order $\epsilon^2$, and the first-passage density, the probability flux at the threshold, is the limit $\sigma^2 \epsilon^{-2} P(E_\epsilon)$ as $\epsilon \downarrow 0$, using that for a one-dimensional diffusion with constant noise and drift continuous in time and affine in $V$ the killed density is continuously differentiable up to the threshold on the open interspike interval. As a pointwise limit of log-concave functions multiplied by a fixed positive constant, the interval likelihood is log-concave. Thus every local maximum of $\ell$ is global; uniqueness is not automatic (for $x \equiv 0$ the filter $k$ is not identifiable). Paninski, Pillow and Simoncelli give the convex-event argument in their Appendix A and compute the likelihood by solving a Fokker-Planck equation.

## Depends on

None.

## Proof depends on

- [Prékopa–Leindler inequality](../../../../Geometry/convex-geometry/convex-bodies/brunn-minkowski-and-pr-kopa-leindler-inequalitie/prekopa-leindler.md)
- [Fokker–Planck equation for a population of leaky integrate-and-fire neurons](../../fokker-planck-population-density-of-integrate-and-fire-neurons/fokker-planck-equation-for-a-population-of-leaky-integrate-and-fire-neurons.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Interspike-interval likelihood as an integral over Gaussian sub-threshold paths with g and sigma fixed.
2. Log-concavity via the Prekopa-Leindler inequality for Gaussian measures of convex path sets.
3. Computation by Fokker-Planck discretization; local-equals-global maximization and the failure of uniqueness without identifiability.

## Sources

- [L. Paninski, J. W. Pillow and E. P. Simoncelli, *Maximum likelihood estimation of a stochastic integrate-and-fire neural encoding model*, Neural Comput. 16 (2004), 2533-2561](https://doi.org/10.1162/0899766042321797)
