# Barton–Rouhani frequency of peak shifts in subdivided populations

When a locus has two alternative stable states, as under underdominance with immigration, a deme occasionally shifts from one to the other by drift; Barton and Rouhani showed that the shift rate falls exponentially with deme size times the depth of the adaptive valley.

Let the frequency $x$ of allele $A$ in a deme of $N$ diploids follow the diffusion $dx = \beta(x)\,dt + \sqrt{x(1-x)/(2N)}\,dW$, where $\beta$ combines underdominant selection (fitnesses $1$, $1-s$, $1+\delta$ for $aa$, $Aa$, $AA$, $0 \le \delta < s < 1$), immigration at rate $m$ from a population fixed for $a$, and mutation from $a$ to $A$ at rate $\mu > 0$, all held fixed as $N \to \infty$. Assume $\beta$ has stable zeros $x_a < x_A$ in $(0,1)$ separated by an unstable zero $x_s$ (so $m$ and $\mu$ are small enough to keep both attractors).

**Theorem (Barton and Rouhani, 1987).** Under the hypotheses above, the mean time $\tau_N$ for the deme started near $x_a$ to reach $x_A$ satisfies, by the Freidlin–Wentzell exit-time asymptotics,

$$
\lim_{N \to \infty}\frac{1}{4N}\log\tau_N = \Delta U, \qquad \Delta U = \int_{x_a}^{x_s}\frac{-\beta(y)}{y(1-y)}\,dy > 0,
$$

so the shift rate $1/\tau_N$ is $\exp(-4N\Delta U)$ to logarithmic accuracy, with a subexponential prefactor computed by the authors. Immigration deepens the valley, so shifts become exponentially rarer as $m$ grows, and when $x_A$ ceases to exist there are no shifts. Without mutation the state $x = 0$ is absorbing and a deme started there never shifts.

## Depends on

- [Directional selection, overdominance and underdominance at one locus](../../selection-migration-and-transmission/one-locus-selection-dynamics/one-locus-viability-selection-regimes.md)
- [Migration–selection balance on an island](../../selection-migration-and-transmission/migration-and-selection/migration-selection-balance-on-an-island.md)

## Proof depends on

- [Directional selection, overdominance and underdominance at one locus](../../selection-migration-and-transmission/one-locus-selection-dynamics/one-locus-viability-selection-regimes.md)
- [Migration–selection balance on an island](../../selection-migration-and-transmission/migration-and-selection/migration-selection-balance-on-an-island.md)
- [Freidlin–Wentzell exit-time and exit-place asymptotics from a domain](../../../../Probability/large-deviations/multiscale-ldp-and-importance-sampling/freidlin-wentzell-small-noise-ldp/freidlin-wentzell-exit-time-and-exit-place-asymptotics.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Diffusion with underdominance, immigration and mutation, and its two attractors.
2. Quasi-potential of the one-dimensional small-noise diffusion.
3. Exponential asymptotics of the shift time and dependence on immigration.

## Sources

- [N. H. Barton and S. Rouhani, *The frequency of shifts between alternative equilibria*, J. Theor. Biol. 125 (1987), 397–418](https://doi.org/10.1016/s0022-5193%2887%2980210-2)
